import Std

/-! Lazy burning is generation under the operation that completes pairs. -/

namespace SteinerFiber

structure SteinerLaw {X : Type} (op : X → X → X) : Prop where
  idem : ∀ x, op x x = x
  comm : ∀ x y, op x y = op y x
  inv : ∀ x y, op x (op x y) = y

inductive Generated {X : Type} (op : X → X → X) (seeds : List X) : X → Prop
  | initial {x} : x ∈ seeds → Generated op seeds x
  | step {x y} : Generated op seeds x → Generated op seeds y → Generated op seeds (op x y)

def Spans {X : Type} (op : X → X → X) (seeds : List X) : Prop :=
  ∀ x, Generated op seeds x

theorem stays_closed {X : Type} {op : X → X → X} {seeds : List X}
    {P : X → Prop} (initial : ∀ x ∈ seeds, P x)
    (closed : ∀ {x y}, P x → P y → P (op x y)) {z : X}
    (hz : Generated op seeds z) : P z := by
  induction hz with
  | initial h => exact initial _ h
  | step _ _ ih₁ ih₂ => exact closed ih₁ ih₂

abbrev Layer := Fin 3
def ternary (i j : Layer) : Layer := Fin.ofNat' 3 (6 - (i.val + j.val))

private theorem three_cases (i : Layer) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have bound := i.isLt
  have val : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  exact val.imp (fun h => Fin.ext h) fun h => h.imp (fun h => Fin.ext h) (fun h => Fin.ext h)

theorem ternary_idem (i : Layer) : ternary i i = i := by
  rcases three_cases i with rfl | rfl | rfl <;> decide

structure Lift {X : Type} (base : X → X → X) (op : (X × Layer) → (X × Layer) → (X × Layer)) : Prop where
  projection : ∀ x y, (op x y).1 = base x.1 y.1
  vertical : ∀ x i j, op (x,i) (x,j) = (x,ternary i j)
  surj : ∀ x y j k, ∃ i, (op (x,i) (y,j)).2 = k

def prodOp {X : Type} (base : X → X → X) (x y : X × Layer) : X × Layer :=
  (base x.1 y.1, ternary x.2 y.2)

private theorem ternary_surj (j k : Layer) : ∃ i, ternary i j = k := by
  refine ⟨ternary j k, ?_⟩
  rcases three_cases j with rfl | rfl | rfl <;>
    rcases three_cases k with rfl | rfl | rfl <;> decide

theorem product_is_lift {X : Type} {base : X → X → X} (law : SteinerLaw base) :
    Lift base (prodOp base) :=
  ⟨fun _ _ => rfl, fun x i j => by simp [prodOp, law.idem],
   fun _ _ j k => ternary_surj j k⟩

def Section {X : Type} (op : (X × Layer) → (X × Layer) → (X × Layer))
    (f : X → Layer) : Prop :=
  ∀ x y, (op (x, f x) (y, f y)).2 = f (op (x, f x) (y, f y)).1

def Extends {X : Type} (f : X → Layer) (seeds : List (X × Layer)) : Prop :=
  ∀ s ∈ seeds, s.2 = f s.1

theorem spans_project {X : Type} {base : X → X → X}
    {op : (X × Layer) → (X × Layer) → (X × Layer)}
    (lift : Lift base op) {seeds : List (X × Layer)} (gen : Spans op seeds) :
    Spans base (seeds.map Prod.fst) := by
  intro x
  have projected : ∀ z : X × Layer, Generated op seeds z →
      Generated base (seeds.map Prod.fst) z.1 := fun z h =>
    stays_closed (fun s hs => Generated.initial (List.mem_map_of_mem hs))
      (fun {u v} hu hv => by rw [lift.projection]; exact Generated.step hu hv) h
  exact projected (x, 0) (gen (x,0))

private theorem covers_base {X : Type} {base : X → X → X}
    {op : (X × Layer) → (X × Layer) → (X × Layer)}
    (lift : Lift base op) (seeds : List (X × Layer))
    (fullBase : Spans base (seeds.map Prod.fst)) (x : X) :
    ∃ i : Layer, Generated op seeds (x,i) := by
  have cover : ∀ {z}, Generated base (seeds.map Prod.fst) z →
      ∃ i : Layer, Generated op seeds (z,i) := by
    intro z hz
    induction hz with
    | initial h =>
      obtain ⟨s, hs, hsx⟩ := List.mem_map.mp h
      rw [← hsx]
      exact ⟨s.2, by cases s; exact Generated.initial hs⟩
    | @step a b _ _ ih₁ ih₂ =>
      obtain ⟨i, hi⟩ := ih₁
      obtain ⟨j, hj⟩ := ih₂
      have pair := Generated.step hi hj
      refine ⟨(op (a,i) (b,j)).2, ?_⟩
      have eq : op (a,i) (b,j) = (base a b,(op (a,i) (b,j)).2) :=
        Prod.ext (lift.projection _ _) rfl
      rwa [eq] at pair
  exact cover (fullBase x)

private theorem generates_vertical {X : Type} {op : (X × Layer) → (X × Layer) → (X × Layer)}
    {base : X → X → X} (lift : Lift base op) {seeds : List (X × Layer)}
    {x : X} {i j : Layer} (different : i ≠ j)
    (hi : Generated op seeds (x,i)) (hj : Generated op seeds (x,j)) :
    ∀ k, Generated op seeds (x,k) := by
  intro k
  have third := Generated.step hi hj
  rw [lift.vertical] at third
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;>
    rcases three_cases k with rfl | rfl | rfl <;>
    first | contradiction | exact hi | exact hj | exact third

theorem lift_criterion {X : Type} [Nonempty X] {base : X → X → X}
    {op : (X × Layer) → (X × Layer) → (X × Layer)}
    (law : SteinerLaw base) (lift : Lift base op) (seeds : List (X × Layer))
    (fullBase : Spans base (seeds.map Prod.fst)) :
    Spans op seeds ↔ ¬ ∃ f, Section op f ∧ Extends f seeds := by
  classical
  constructor
  · rintro gen ⟨f, preserves, matchesSeeds⟩
    have inGraph (z : X × Layer) : z.2 = f z.1 :=
      stays_closed matchesSeeds (fun {u v} hu hv => by
        cases u with
        | mk x i =>
          cases v with
          | mk y j =>
            dsimp at hu hv
            subst i
            subst j
            exact preserves x y) (gen z)
    let x := Classical.choice (inferInstance : Nonempty X)
    have h0 : (0 : Layer) = f x := inGraph (x,0)
    have h1 : (1 : Layer) = f x := inGraph (x,1)
    exact (by decide : (0 : Layer) ≠ 1) (h0.trans h1.symm)
  · intro noSection
    have cover := covers_base lift seeds fullBase
    let f (x : X) : Layer := Classical.choose (cover x)
    have marked (x : X) : Generated op seeds (x,f x) := Classical.choose_spec (cover x)
    by_cases repeated : ∃ x i, Generated op seeds (x,i) ∧ i ≠ f x
    · obtain ⟨x, i, present, diff⟩ := repeated
      have allLayers := generates_vertical lift diff present (marked x)
      rintro ⟨w,k⟩
      let y := base x w
      obtain ⟨l, targetLayer⟩ := lift.surj x y (f y) k
      have proj : (op (x,l) (y,f y)).1 = w := by
        rw [lift.projection]
        exact law.inv x w
      have eq : op (x,l) (y,f y) = (w,k) := Prod.ext proj targetLayer
      rw [← eq]
      exact Generated.step (allLayers l) (marked y)
    · have uniqueAt (x : X) (i : Layer) (h : Generated op seeds (x,i)) : i = f x := by
        exact Classical.byContradiction fun hne => repeated ⟨x,i,h,hne⟩
      exfalso
      apply noSection
      refine ⟨f, ?_, ?_⟩
      · intro x y
        let w := op (x,f x) (y,f y)
        exact uniqueAt w.1 w.2 (Generated.step (marked x) (marked y))
      · rintro ⟨x,i⟩ h
        exact uniqueAt x i (Generated.initial h)

def next (i : Layer) : Layer := Fin.ofNat' 3 (i.val + 1)

def boseLayer (i j : Layer) : Layer :=
  if i = j then next i else if next i = j then i else j

def boseOp {X : Type} [DecidableEq X] (base : X → X → X) (x y : X × Layer) : X × Layer :=
  (base x.1 y.1, if x.1 = y.1 then ternary x.2 y.2 else boseLayer x.2 y.2)

private theorem bose_surj (j k : Layer) : ∃ i, boseLayer i j = k := by
  refine ⟨boseLayer k j, ?_⟩
  rcases three_cases j with rfl | rfl | rfl <;>
    rcases three_cases k with rfl | rfl | rfl <;> decide

theorem bose_is_lift {X : Type} [DecidableEq X] {base : X → X → X}
    (law : SteinerLaw base) : Lift base (boseOp base) :=
  ⟨fun _ _ => rfl, fun x i j => by simp [boseOp, law.idem], fun x y j k => by
    by_cases same : x = y
    · simpa [boseOp, same] using ternary_surj j k
    · simpa [boseOp, same] using bose_surj j k⟩

private theorem boseLayer_comm (i j : Layer) : boseLayer i j = boseLayer j i := by
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;> decide

private theorem boseLayer_inv (i j : Layer) : boseLayer i (boseLayer i j) = j := by
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;> decide

private theorem ternary_comm (i j : Layer) : ternary i j = ternary j i := by
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;> decide

private theorem ternary_inv (i j : Layer) : ternary i (ternary i j) = j := by
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;> decide

theorem bose_steiner {X : Type} [DecidableEq X] {base : X → X → X}
    (law : SteinerLaw base) : SteinerLaw (boseOp base) := by
  constructor
  · rintro ⟨x,i⟩
    simp [boseOp, law.idem, ternary_idem]
  · rintro ⟨x,i⟩ ⟨y,j⟩
    by_cases same : x = y
    · subst y
      simp [boseOp, ternary_comm]
    · simp [boseOp, same, Ne.symm same, law.comm, boseLayer_comm]
  · rintro ⟨x,i⟩ ⟨y,j⟩
    by_cases same : x = y
    · subst y
      simp [boseOp, law.idem, ternary_inv]
    · have diff : x ≠ base x y := by
        intro contra
        have h := congrArg (base x) contra
        rw [law.idem, law.inv] at h
        exact same h
      simp [boseOp, same, diff, law.inv, boseLayer_inv]

private theorem contains_at_most_three (a b c : Nat)
    (ha : a = 0 ∨ a = b + 1) (hb : b = 0 ∨ b = c + 1)
    (hc : c = 0 ∨ c = a + 1) : a + b + c ≤ 3 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> omega

private theorem color_partition_length {X : Type} (f : X → Layer) (xs : List X) :
    xs.length = xs.countP (fun x => f x == 0) + xs.countP (fun x => f x == 1) +
      xs.countP (fun x => f x == 2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases three_cases (f x) with h | h | h <;>
      simp [List.countP_cons, h] <;> omega

private theorem countP_image {X : Type} (p : X → Bool) (g : X → X) (xs ys : List X)
    (h : ((xs.map g) : List X).Perm ys) :
    xs.countP (p ∘ g) = ys.countP p := by
  rw [← List.countP_map]
  exact h.countP_eq p

private theorem nodup_perm {X : Type} [DecidableEq X] {xs ys : List X}
    (nx : xs.Nodup) (ny : ys.Nodup) (mem : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have empty : ys = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
      have h := (mem a).mpr ha
      simp at h
    simp [empty]
  | cons a rest ih =>
    have nh := List.nodup_cons.mp nx
    have there := (mem a).mp (by simp)
    have restPerm : rest.Perm (ys.erase a) := by
      apply ih nh.2 (ny.erase a)
      intro b
      by_cases same : b = a
      · subst b
        exact ⟨fun h => False.elim (nh.1 h), fun h => False.elim (ny.not_mem_erase h)⟩
      · rw [List.mem_erase_of_ne same, ← mem]
        simp [same]
    exact (restPerm.cons a).trans (List.perm_cons_erase there).symm

private theorem remainders_have_same_count {X : Type} [DecidableEq X]
    {base : X → X → X} (law : SteinerLaw base) (xs : List X)
    (nodup : xs.Nodup) (all : ∀ x, x ∈ xs) (x : X) :
    ((xs.erase x).map (base x)).Perm (xs.erase x) := by
  apply nodup_perm
  · have imply (a b : X) (different : a ≠ b) : base x a ≠ base x b := by
      intro equality
      have h := congrArg (base x) equality
      rw [law.inv, law.inv] at h
      exact different h
    exact List.Pairwise.map (base x) imply (nodup.erase x)
  · exact nodup.erase x
  · intro y
    constructor
    · intro membership
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp membership
      have differs : base x z ≠ x := by
        intro equality
        have h := congrArg (base x) equality
        rw [law.inv, law.idem] at h
        subst z
        exact nodup.not_mem_erase hz
      exact (List.mem_erase_of_ne differs).mpr (all _)
    · intro membership
      have different : base x y ≠ x := by
        intro equality
        have h := congrArg (base x) equality
        rw [law.inv, law.idem] at h
        subst y
        exact nodup.not_mem_erase membership
      exact List.mem_map.mpr ⟨base x y, (List.mem_erase_of_ne different).mpr (all _), law.inv x y⟩

private theorem bose_count_relation {X : Type} [DecidableEq X]
    {base : X → X → X} (law : SteinerLaw base) (xs : List X)
    (nodup : xs.Nodup) (all : ∀ x, x ∈ xs)
    {f : X → Layer} (preserves : Section (boseOp base) f) (i : Layer) :
    let count (j : Layer) := xs.countP (fun x => f x == j)
    count i = 0 ∨ count i = count (next i) + 1 := by
  dsimp
  by_cases absent : xs.countP (fun x => f x == i) = 0
  · exact Or.inl absent
  have positive : 0 < xs.countP (fun x => f x == i) := by omega
  obtain ⟨x,hx,shade⟩ := List.countP_pos_iff.mp positive
  have fx : f x = i := beq_iff_eq.mp shade
  have perm := remainders_have_same_count law xs nodup all x
  let p (y : X) : Bool := f y == next i
  let q (y : X) : Bool := f y == i
  have correct : ∀ y ∈ xs.erase x, p (base x y) ↔ q y := by
    intro y hy
    have different : x ≠ y := by
      intro same
      subst y
      exact nodup.not_mem_erase hy
    have h := (preserves x y).symm
    have form : f (base x y) = boseLayer i (f y) := by
      simpa [boseOp, different, fx] using h
    unfold p q
    rw [form]
    rcases three_cases i with rfl | rfl | rfl <;>
      rcases three_cases (f y) with eq | eq | eq <;> rw [eq] <;> decide
  have same := countP_image p (base x) (xs.erase x) (xs.erase x) perm
  have counts := List.countP_congr correct
  have equalCount : (xs.erase x).countP q = (xs.erase x).countP p :=
    counts.symm.trans same
  have move := List.perm_cons_erase (all x)
  have qsum := move.countP_eq q
  have psum := move.countP_eq p
  have marked : q x = true := by simp [q, fx]
  have unmarked : p x = false := by
    unfold p
    rw [fx]
    rcases three_cases i with rfl | rfl | rfl <;> decide
  simp only [List.countP_cons, marked, unmarked, Bool.false_eq_true, if_true, if_false,
    Nat.add_zero] at qsum psum
  exact Or.inr (qsum.trans (by rw [equalCount, ← psum]))

theorem bose_no_section {X : Type} [DecidableEq X] {base : X → X → X}
    (law : SteinerLaw base) (xs : List X) (nodup : xs.Nodup) (all : ∀ x, x ∈ xs)
    (large : 3 < xs.length) : ¬ ∃ f, Section (boseOp base) f := by
  rintro ⟨f, valid⟩
  have rel₀ := bose_count_relation law xs nodup all valid 0
  have rel₁ := bose_count_relation law xs nodup all valid 1
  have rel₂ := bose_count_relation law xs nodup all valid 2
  change _ ∨ _ = xs.countP (fun x => f x == 1) + 1 at rel₀
  change _ ∨ _ = xs.countP (fun x => f x == 2) + 1 at rel₁
  change _ ∨ _ = xs.countP (fun x => f x == 0) + 1 at rel₂
  have bound := contains_at_most_three _ _ _ rel₀ rel₁ rel₂
  rw [← color_partition_length] at bound
  exact (Nat.not_le_of_gt large) bound

def CanGenerate {X : Type} (op : X → X → X) (k : Nat) : Prop :=
  ∃ seeds : List X, seeds.length ≤ k ∧ Spans op seeds

theorem bose_preserves_rank {X : Type} [Nonempty X] [DecidableEq X] {base : X → X → X}
    (law : SteinerLaw base) (xs : List X) (nodup : xs.Nodup) (all : ∀ x, x ∈ xs)
    (large : 3 < xs.length) (k : Nat) :
    CanGenerate (boseOp base) k ↔ CanGenerate base k := by
  let lift := bose_is_lift law
  constructor
  · rintro ⟨seeds,len,gen⟩
    exact ⟨seeds.map Prod.fst, by simpa using len, spans_project lift gen⟩
  · rintro ⟨seeds,len,gen⟩
    let upstairs : List (X × Layer) := seeds.map (fun x => (x,0))
    have fullBase : Spans base (upstairs.map Prod.fst) := by
      simpa [upstairs, List.map_map, Function.comp_def] using gen
    refine ⟨upstairs, by simpa [upstairs] using len, (lift_criterion law lift _ fullBase).mpr ?_⟩
    rintro ⟨f,h,_⟩
    exact bose_no_section law xs nodup all large ⟨f,h⟩

def ProductHom {X : Type} (base : X → X → X) (f : X → Layer) : Prop :=
  ∀ x y, f (base x y) = ternary (f x) (f y)

theorem product_generation_criterion {X : Type} [Nonempty X] {base : X → X → X}
    (law : SteinerLaw base) (seeds : List (X × Layer))
    (fullBase : Spans base (seeds.map Prod.fst)) :
    Spans (prodOp base) seeds ↔ ¬ ∃ f, ProductHom base f ∧ Extends f seeds := by
  rw [lift_criterion law (product_is_lift law) seeds fullBase]
  constructor <;> intro absent <;> rintro ⟨f,preserves,extends'⟩ <;>
    apply absent <;> refine ⟨f, ?_, extends'⟩ <;> intro x y <;>
    exact (preserves x y).symm

theorem product_rank_bounds {X : Type} [Nonempty X] {base : X → X → X}
    (law : SteinerLaw base) (k : Nat) :
    (CanGenerate (prodOp base) k → CanGenerate base k) ∧
    (CanGenerate base k → CanGenerate (prodOp base) (k + 1)) := by
  classical
  constructor
  · rintro ⟨seeds,len,gen⟩
    exact ⟨seeds.map Prod.fst, by simpa using len, spans_project (product_is_lift law) gen⟩
  · rintro ⟨seeds,len,gen⟩
    have existsSeed : ∃ x, x ∈ seeds := by
      let w := Classical.choice (inferInstance : Nonempty X)
      have witnessed (x : X) (h : Generated base seeds x) : ∃ y, y ∈ seeds := by
        induction h with
        | initial h => exact ⟨_,h⟩
        | step _ _ ih _ => exact ih
      exact witnessed w (gen w)
    obtain ⟨s,hs⟩ := existsSeed
    let lift := product_is_lift law
    let more : List (X × Layer) := (s,1) :: seeds.map (fun x => (x,0))
    have fullBase : Spans base (more.map Prod.fst) := by
      intro w
      apply stays_closed (op := base) (seeds := seeds) (P := Generated base (more.map Prod.fst))
      · intro x hx
        exact Generated.initial (by simp [more, List.map_map, hx])
      · exact Generated.step
      · exact gen w
    refine ⟨more, by simpa [more, Nat.succ_le_succ_iff] using Nat.succ_le_succ len,
      (lift_criterion law lift _ fullBase).mpr ?_⟩
    rintro ⟨f,_,agrees⟩
    have one : (1 : Layer) = f s := agrees (s,1) (by simp [more])
    have zero : (0 : Layer) = f s :=
      agrees (s,0) (List.mem_cons_of_mem _ (List.mem_map_of_mem hs))
    exact (by decide : (1 : Layer) ≠ 0) (one.trans zero.symm)

#print axioms lift_criterion
#print axioms bose_preserves_rank
#print axioms product_generation_criterion
#print axioms product_rank_bounds

end SteinerFiber
