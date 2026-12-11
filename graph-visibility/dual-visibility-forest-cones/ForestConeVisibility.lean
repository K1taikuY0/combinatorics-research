import Std

namespace ForestConeVisibility

def coneAdj {V : Type} (adj : V → V → Prop) : Option V → Option V → Prop
  | none, none => False
  | some x, some y => adj x y
  | _, _ => True

/-- At diameter at most two, only nonadjacent pairs on the same side
of a set need an outside common neighbor. -/
def Dual {V : Type} (adj : V → V → Prop) (inSet : V → Bool) : Prop :=
  ∀ x y, x ≠ y → ¬ adj x y → inSet x = inSet y →
    ∃ z, adj x z ∧ adj z y ∧ inSet z = false

def RimCondition {V : Type} (adj : V → V → Prop) (mark : V → Bool) : Prop :=
  ∀ x y, x ≠ y → ¬ adj x y → mark x = mark y →
    ∃ z, adj x z ∧ adj z y ∧ mark z = false

def extend {V : Type} (mark : V → Bool) : Option V → Bool
  | none => true
  | some x => mark x

theorem cone_criterion {V : Type} (adj : V → V → Prop) (mark : V → Bool) :
    Dual (coneAdj adj) (extend mark) ↔ RimCondition adj mark := by
  constructor
  · intro good x y distinct absent equal
    have h := good (some x) (some y) (fun same => distinct (Option.some.inj same)) absent equal
    obtain ⟨z, xz, zy, outside⟩ := h
    cases z with
    | none => contradiction
    | some z => exact ⟨z, xz, zy, outside⟩
  · intro good x y distinct absent equal
    cases x <;> cases y
    · exact False.elim (distinct rfl)
    · exact False.elim (absent trivial)
    · exact False.elim (absent trivial)
    · rename_i x y
      obtain ⟨z, xz, zy, outside⟩ := good x y (fun h => distinct (congrArg some h)) absent equal
      exact ⟨some z, xz, zy, outside⟩

theorem complementary_class {V : Type} (adj : V → V → Prop) (mark : V → Bool) :
    Dual (coneAdj adj) (fun x => !(extend mark x)) := by
  intro x y distinct absent _
  cases x <;> cases y
  · exact False.elim (distinct rfl)
  · exact False.elim (absent trivial)
  · exact False.elim (absent trivial)
  · exact ⟨none, trivial, trivial, rfl⟩

def HasDualColoring {V : Type} (adj : V → V → Prop) (k : Nat) : Prop :=
  ∃ c : Option V → Fin k, ∀ i, Dual (coneAdj adj) (fun x => decide (c x = i))

theorem zero_colors_impossible {V : Type} (adj : V → V → Prop) :
    ¬ HasDualColoring adj 0 := by
  rintro ⟨c, _⟩
  exact Fin.elim0 (c none)

theorem one_color_iff_complete {V : Type} (adj : V → V → Prop) :
    HasDualColoring adj 1 ↔ ∀ x y, x ≠ y → adj x y := by
  constructor
  · rintro ⟨c, h⟩ x y distinct
    apply Classical.byContradiction
    intro absent
    have constant (v : Option V) : c v = 0 :=
      Fin.ext (show (c v).val = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (c v).isLt))
    obtain ⟨z, _, _, outside⟩ := h 0 (some x) (some y)
      (fun eq => distinct (Option.some.inj eq)) absent (by simp [constant])
    simp [constant] at outside
  · intro complete
    refine ⟨fun _ => 0, ?_⟩
    intro i x y distinct absent _
    cases x <;> cases y
    · exact False.elim (distinct rfl)
    · exact False.elim (absent trivial)
    · exact False.elim (absent trivial)
    · exact False.elim (absent (complete _ _ (fun eq => distinct (congrArg some eq))))

private def binaryColor (marked : Bool) : Fin 2 := if marked then 0 else 1

private theorem identifies_zero (b : Bool) : decide (binaryColor b = 0) = b := by
  cases b <;> decide

private theorem identifies_one (b : Bool) : decide (binaryColor b = 1) = !b := by
  cases b <;> decide

theorem two_colors_of_marking {V : Type} {adj : V → V → Prop}
    (has : ∃ mark, RimCondition adj mark) : HasDualColoring adj 2 := by
  obtain ⟨mark, good⟩ := has
  let c (x : Option V) : Fin 2 := binaryColor (extend mark x)
  refine ⟨c, ?_⟩
  intro i
  have two : i = 0 ∨ i = 1 := by
    have bound := i.isLt
    have val : i.val = 0 ∨ i.val = 1 := by omega
    exact val.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rcases two with rfl | rfl
  · have e : (fun x => decide (c x = 0)) = extend mark := by
      funext x
      exact identifies_zero (extend mark x)
    rw [e]
    exact (cone_criterion adj mark).mpr good
  · have e : (fun x => decide (c x = 1)) = fun x => !(extend mark x) := by
      funext x
      exact identifies_one (extend mark x)
    rw [e]
    exact complementary_class adj mark

theorem colorable_iff_markable {V : Type} (adj : V → V → Prop) :
    (∃ k, HasDualColoring adj k) ↔ ∃ mark, RimCondition adj mark := by
  constructor
  · rintro ⟨k, c, good⟩
    let mark (x : V) := decide (c (some x) = c none)
    have ext : extend mark = fun x => decide (c x = c none) := by
      funext x
      cases x <;> simp [extend, mark]
    exact ⟨mark, (cone_criterion adj mark).mp (ext ▸ good (c none))⟩
  · intro has
    exact ⟨2, two_colors_of_marking has⟩

/-- Restriction is permitted when every real common neighbor of the
chosen nonadjacent rim pair belongs to the smaller graph. -/
theorem restrict_marking {V W : Type} {adjV : V → V → Prop} {adjW : W → W → Prop}
    (f : W → V) (inj : ∀ {x y}, f x = f y → x = y)
    (induced : ∀ {x y}, adjV (f x) (f y) ↔ adjW x y)
    (closed : ∀ {x y z}, x ≠ y → ¬ adjW x y → adjV (f x) z → adjV z (f y) →
      ∃ w, f w = z)
    {mark : V → Bool} (large : RimCondition adjV mark) :
    RimCondition adjW (mark ∘ f) := by
  intro x y distinct absent same
  obtain ⟨z, xz, zy, outside⟩ := large (f x) (f y) (fun h => distinct (inj h))
    (fun h => absent (induced.mp h)) same
  obtain ⟨w, equality⟩ := closed distinct absent xz zy
  subst z
  exact ⟨w, induced.mp xz, induced.mp zy, outside⟩

/-- An induced embedding that keeps every witness for an internal
nonadjacent pair. Connected induced subtrees of a forest have this
property, as do componentwise subtree embeddings in distinct parts. -/
structure PreservesWitnesses {V W : Type}
    (adjV : V → V → Prop) (adjW : W → W → Prop) where
  map : W → V
  injective : ∀ {x y}, map x = map y → x = y
  induced : ∀ {x y}, adjV (map x) (map y) ↔ adjW x y
  complete : ∀ {x y z}, x ≠ y → ¬ adjW x y → adjV (map x) z → adjV z (map y) →
    ∃ w, map w = z

theorem obstruction_transfers {V W : Type} {adjV : V → V → Prop}
    {adjW : W → W → Prop} (embed : PreservesWitnesses adjV adjW)
    (obstruction : ¬ ∃ k, HasDualColoring adjW k) :
    ¬ ∃ k, HasDualColoring adjV k := by
  intro finite
  obtain ⟨mark, good⟩ := (colorable_iff_markable adjV).mp finite
  exact obstruction ((colorable_iff_markable adjW).mpr
    ⟨_, restrict_marking embed.map embed.injective embed.induced embed.complete good⟩)

def onEdges {n : Nat} (edges : List (Fin n × Fin n)) (x y : Fin n) : Bool :=
  edges.contains (x,y) || edges.contains (y,x)

def checks {n : Nat} (edge : Fin n → Fin n → Bool) (mark : Fin n → Bool) : Bool :=
  (List.finRange n).all fun x => (List.finRange n).all fun y =>
    x == y || edge x y || mark x != mark y ||
    (List.finRange n).any fun z => edge x z && edge z y && !mark z

private theorem mem_range {n : Nat} (i : Fin n) : i ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem checks_correct {n : Nat} (edge : Fin n → Fin n → Bool) (mark : Fin n → Bool) :
    checks edge mark = true ↔ RimCondition (fun x y => edge x y = true) mark := by
  constructor
  · intro valid x y distinct missing same
    have h := List.all_eq_true.mp (List.all_eq_true.mp valid x (mem_range x)) y (mem_range y)
    simpa [distinct, missing, same, List.any_eq_true, mem_range, and_assoc] using h
  · intro good
    apply List.all_eq_true.mpr
    intro x _
    apply List.all_eq_true.mpr
    intro y _
    by_cases equal : x = y
    · simp [equal]
    by_cases edgePresent : edge x y = true
    · simp [edgePresent]
    by_cases same : mark x = mark y
    · obtain ⟨z, left, right, zero⟩ := good x y equal edgePresent same
      have h : (List.finRange n).any (fun z => edge x z && edge z y && !mark z) = true :=
        List.any_eq_true.mpr ⟨z, mem_range z, by simp [left, right, zero]⟩
      simp [h]
    · simp [same]

def truthRows : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (truthRows n).flatMap fun t => [Fin.cases false t, Fin.cases true t]

theorem truth_rows_complete (n : Nat) (t : Fin n → Bool) : t ∈ truthRows n := by
  induction n with
  | zero =>
    have eq : t = Fin.elim0 := funext fun x => Fin.elim0 x
    simp [truthRows, eq]
  | succ n ih =>
    unfold truthRows
    apply List.mem_flatMap.mpr
    refine ⟨fun i => t i.succ, ih _, ?_⟩
    have eq : Fin.cases (t 0) (fun i => t i.succ) = t := by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl
    cases h : t 0 <;> simp_all

def permit {n : Nat} (edges : List (Fin n × Fin n)) : Bool :=
  (truthRows n).any (checks (onEdges edges))

theorem impossible_of_check {n : Nat} (edges : List (Fin n × Fin n))
    (test : permit edges = false) :
    ¬ ∃ k, HasDualColoring (fun x y => onEdges edges x y = true) k := by
  intro finite
  obtain ⟨t, ht⟩ := (colorable_iff_markable _).mp finite
  have check := (checks_correct (onEdges edges) t).mpr ht
  have success : permit edges = true :=
    List.any_eq_true.mpr ⟨t, truth_rows_complete _ _, check⟩
  simp_all

def path6 : List (Fin 6 × Fin 6) := [(0,1),(1,2),(2,3),(3,4),(4,5)]
def fork6 : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(1,4),(2,5)]
def fork7 : List (Fin 7 × Fin 7) := [(0,1),(0,2),(1,3),(1,4),(2,5),(2,6)]
def claw7 : List (Fin 7 × Fin 7) := [(0,1),(0,2),(0,3),(1,4),(2,5),(3,6)]

/- The individual computations are checked by the Lean kernel. -/
set_option maxHeartbeats 3000000 in
theorem four_tree_obstructions :
    (¬ ∃ k, HasDualColoring (fun x y => onEdges path6 x y = true) k) ∧
    (¬ ∃ k, HasDualColoring (fun x y => onEdges fork6 x y = true) k) ∧
    (¬ ∃ k, HasDualColoring (fun x y => onEdges fork7 x y = true) k) ∧
    (¬ ∃ k, HasDualColoring (fun x y => onEdges claw7 x y = true) k) :=
  ⟨impossible_of_check path6 (by decide), impossible_of_check fork6 (by decide),
   impossible_of_check fork7 (by decide), impossible_of_check claw7 (by decide)⟩

def isolates3 : List (Fin 3 × Fin 3) := []
def twoPaths3 : List (Fin 6 × Fin 6) := [(0,1),(1,2),(3,4),(4,5)]
def path4AndIsolate : List (Fin 5 × Fin 5) := [(0,1),(1,2),(2,3)]

set_option maxHeartbeats 3000000 in
theorem three_disconnected_obstructions :
    (¬ ∃ k, HasDualColoring (fun x y => onEdges isolates3 x y = true) k) ∧
    (¬ ∃ k, HasDualColoring (fun x y => onEdges twoPaths3 x y = true) k) ∧
    (¬ ∃ k, HasDualColoring (fun x y => onEdges path4AndIsolate x y = true) k) :=
  ⟨impossible_of_check isolates3 (by decide), impossible_of_check twoPaths3 (by decide),
   impossible_of_check path4AndIsolate (by decide)⟩

inductive HasForestObstruction {V : Type} (adj : V → V → Prop) : Prop
  | longPath : PreservesWitnesses adj (fun x y => onEdges path6 x y = true) → HasForestObstruction adj
  | extraShallowArm :
      PreservesWitnesses adj (fun x y => onEdges fork6 x y = true) → HasForestObstruction adj
  | twoLargeArms :
      PreservesWitnesses adj (fun x y => onEdges fork7 x y = true) → HasForestObstruction adj
  | threeDeepArms :
      PreservesWitnesses adj (fun x y => onEdges claw7 x y = true) → HasForestObstruction adj
  | threeParts :
      PreservesWitnesses adj (fun x y => onEdges isolates3 x y = true) → HasForestObstruction adj
  | twoNoncliqueParts :
      PreservesWitnesses adj (fun x y => onEdges twoPaths3 x y = true) → HasForestObstruction adj
  | widePart :
      PreservesWitnesses adj (fun x y => onEdges path4AndIsolate x y = true) → HasForestObstruction adj

theorem forest_obstruction_prevents_coloring {V : Type} {adj : V → V → Prop}
    (h : HasForestObstruction adj) : ¬ ∃ k, HasDualColoring adj k := by
  obtain ⟨a,b,c,d⟩ := four_tree_obstructions
  obtain ⟨e,f,g⟩ := three_disconnected_obstructions
  cases h with
  | longPath embed => exact obstruction_transfers embed a
  | extraShallowArm embed => exact obstruction_transfers embed b
  | twoLargeArms embed => exact obstruction_transfers embed c
  | threeDeepArms embed => exact obstruction_transfers embed d
  | threeParts embed => exact obstruction_transfers embed e
  | twoNoncliqueParts embed => exact obstruction_transfers embed f
  | widePart embed => exact obstruction_transfers embed g

inductive Arm (n : Nat) where
  | root
  | leaf (i : Fin n)
  deriving DecidableEq

def armAdj {n : Nat} : Arm n → Arm n → Prop
  | .root, .leaf _ | .leaf _, .root => True
  | _, _ => False

def doubleStar {m n : Nat} : Sum (Arm m) (Arm n) → Sum (Arm m) (Arm n) → Prop
  | .inl v, .inl w => armAdj v w
  | .inr v, .inr w => armAdj v w
  | .inl .root, .inr .root | .inr .root, .inl .root => True
  | _, _ => False

def starUnion {m n : Nat} : Sum (Arm m) (Arm n) → Sum (Arm m) (Arm n) → Prop
  | .inl v, .inl w => armAdj v w
  | .inr v, .inr w => armAdj v w
  | _, _ => False

theorem double_star_marking (m n : Nat) :
    ∃ c, @RimCondition (Sum (Arm m) (Arm n)) doubleStar c := by
  let c : Sum (Arm m) (Arm n) → Bool
    | .inl .root | .inr .root => false
    | .inl (.leaf _) => false
    | .inr (.leaf _) => true
  refine ⟨c, ?_⟩
  intro x y distinct absent same
  cases x with
  | inl x =>
    cases y with
    | inr y =>
      cases x <;> cases y
      · exact False.elim (absent trivial)
      · contradiction
      · exact ⟨.inl .root, trivial, trivial, rfl⟩
      · contradiction
    | inl y =>
      cases x <;> cases y
      · contradiction
      · exact False.elim (absent trivial)
      · exact False.elim (absent trivial)
      · exact ⟨.inl .root, trivial, trivial, rfl⟩
  | inr x =>
    cases y with
    | inl y =>
      cases x <;> cases y
      · exact False.elim (absent trivial)
      · exact ⟨.inl .root, trivial, trivial, rfl⟩
      · contradiction
      · contradiction
    | inr y =>
      cases x <;> cases y
      · contradiction
      · exact False.elim (absent trivial)
      · exact False.elim (absent trivial)
      · exact ⟨.inr .root, trivial, trivial, rfl⟩

theorem star_and_small_marking (m n : Nat) (small : n ≤ 1) :
    ∃ c, @RimCondition (Sum (Arm m) (Arm n)) starUnion c := by
  let c : Sum (Arm m) (Arm n) → Bool := Sum.elim (fun _ => false) (fun _ => true)
  refine ⟨c, ?_⟩
  intro x y distinct absent same
  cases x with
  | inl x =>
    cases y with
    | inr y => contradiction
    | inl y =>
      cases x <;> cases y
      · contradiction
      · exact False.elim (absent trivial)
      · exact False.elim (absent trivial)
      · exact ⟨.inl .root, trivial, trivial, rfl⟩
  | inr x =>
    cases y with
    | inl y => contradiction
    | inr y =>
      cases x <;> cases y
      · contradiction
      · exact False.elim (absent trivial)
      · exact False.elim (absent trivial)
      · rename_i i j
        have hi := i.isLt
        have hj := j.isLt
        exact False.elim (distinct (congrArg (fun k => Sum.inr (Arm.leaf k)) (Fin.ext (by omega))))

/-- A diameter-four tree with no obstruction has two depth-two arms.
The first has one outer leaf, and the second can have arbitrarily many. -/
inductive BroomVertex (n : Nat) where
  | center
  | firstJoint
  | secondJoint
  | tip
  | fan (i : Fin n)
  deriving DecidableEq

open BroomVertex

def broomAdj {n : Nat} : BroomVertex n → BroomVertex n → Prop
  | center, firstJoint | firstJoint, center => True
  | center, secondJoint | secondJoint, center => True
  | firstJoint, tip | tip, firstJoint => True
  | secondJoint, fan _ | fan _, secondJoint => True
  | _, _ => False

def broomMark {n : Nat} : BroomVertex n → Bool
  | firstJoint | tip => true
  | _ => false

theorem broom_marking (n : Nat) : RimCondition (@broomAdj n) broomMark := by
  intro x y distinct absent same
  cases x <;> cases y
  all_goals first
    | contradiction
    | exact False.elim (absent trivial)
    | exact ⟨secondJoint, trivial, trivial, rfl⟩

theorem permitted_families (m n : Nat) (small : n ≤ 1) :
    HasDualColoring (@doubleStar m n) 2 ∧
    HasDualColoring (@starUnion m n) 2 ∧
    HasDualColoring (@broomAdj n) 2 :=
  ⟨two_colors_of_marking (double_star_marking m n),
    two_colors_of_marking (star_and_small_marking m n small),
    two_colors_of_marking ⟨_, broom_marking n⟩⟩

#print axioms colorable_iff_markable
#print axioms one_color_iff_complete
#print axioms restrict_marking
#print axioms four_tree_obstructions
#print axioms forest_obstruction_prevents_coloring
#print axioms permitted_families

end ForestConeVisibility
