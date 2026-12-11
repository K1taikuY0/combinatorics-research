import Std

namespace ExactCupCost

abbrev Distance := Nat → Nat → Nat

/-- A weighted binary merger tree. Leaves record the initial cup locations. -/
inductive Build (d : Distance) : List Nat → Nat → Nat → Prop
  | single (x : Nat) : Build d [x] x 0
  | join {a b : List Nat} {x y u v : Nat} (src : Build d a x u) (dst : Build d b y v)
      (jump : d x y = a.length) : Build d (a ++ b) y (u + v + a.length)

theorem Build.root_mem {d : Distance} {s : List Nat} {t c : Nat} (h : Build d s t c) : t ∈ s := by
  induction h with
  | single => simp
  | join _ _ _ _ inRight => exact List.mem_append.mpr (Or.inr inRight)

def TreeCost (d : Distance) (s : List Nat) (t c : Nat) : Prop :=
  ∃ leaves, leaves.Perm s ∧ Build d leaves t c

def splits (s : List Nat) : List (List Nat × List Nat) :=
  match s with
  | [] => [([], [])]
  | x :: tail =>
    (splits tail).flatMap (fun (a,b) => [(x :: a,b), (a,x :: b)])

private theorem cons_middle (x : Nat) (a b : List Nat) :
    (a ++ x :: b).Perm (x :: (a ++ b)) := by
  induction a with
  | nil => exact List.Perm.refl _
  | cons v tail ih => exact (ih.cons v).trans (List.Perm.swap x v _)

theorem splits_sound {s a b : List Nat} (h : (a,b) ∈ splits s) : (a ++ b).Perm s := by
  induction s generalizing a b with
  | nil =>
    have e : a = [] ∧ b = [] := by simpa [splits] using h
    simp [e.1, e.2]
  | cons x tail ih =>
    rw [splits, List.mem_flatMap] at h
    obtain ⟨⟨aa,bb⟩, hs, eq⟩ := h
    have down := ih hs
    simp at eq
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact down.cons x
    · exact (cons_middle _ _ _).trans (down.cons x)

theorem split_by_predicate (s : List Nat) (p : Nat → Bool) :
    (s.filter p, s.filter (fun x => !p x)) ∈ splits s := by
  induction s with
  | nil => simp [splits]
  | cons x tail ih =>
    rw [splits, List.mem_flatMap]
    refine ⟨(tail.filter p, tail.filter (fun x => !p x)), ih, ?_⟩
    cases hx : p x <;> simp [List.filter_cons, hx]

private theorem disjoint_of_append_nodup {a b : List Nat} (h : (a ++ b).Nodup) :
    ∀ x ∈ a, x ∉ b := by
  induction a with
  | nil => simp
  | cons x tail ih =>
    have clear := List.nodup_cons.mp h
    intro v mem inp
    rcases List.mem_cons.mp mem with rfl | j
    · exact clear.1 (List.mem_append.mpr (Or.inr inp))
    · exact ih clear.2 v j inp

private theorem split_permutations {s a b : List Nat} (uniq : s.Nodup)
    (perm : (a ++ b).Perm s) :
    ∃ x y, (x,y) ∈ splits s ∧ a.Perm x ∧ b.Perm y := by
  let p := fun v => decide (v ∈ a)
  have separate := disjoint_of_append_nodup (perm.symm.nodup uniq)
  have left : a.filter p = a := List.filter_eq_self.mpr (by
    intro v hv; simpa [p] using hv)
  have right : b.filter p = [] := List.filter_eq_nil_iff.mpr (by
    intro v hv
    simp [p]
    exact fun ha => separate v ha hv)
  have left' : a.filter (fun v => !p v) = [] := List.filter_eq_nil_iff.mpr (by
    intro v hv; simpa [p] using hv)
  have right' : b.filter (fun v => !p v) = b := List.filter_eq_self.mpr (by
    intro v hv
    simp [p]
    exact fun ha => separate v ha hv)
  have aPerm := perm.filter p
  have bPerm := perm.filter (fun v => !p v)
  rw [List.filter_append, left, right, List.append_nil] at aPerm
  rw [List.filter_append, left', right', List.nil_append] at bPerm
  exact ⟨s.filter p, s.filter (fun x => !p x), split_by_predicate s p, aPerm, bPerm⟩

/-- Enumerate weights by the last merger, using the support size as recursion fuel.
Tabulating the least weight of each state implements the minimum-cost recurrence. -/
def costs (d : Distance) : Nat → List Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, s, t =>
    (if s = [t] then [0] else []) ++
      (splits s).flatMap (fun (a,b) => a.flatMap (fun x =>
        if d x t = a.length then
          (costs d fuel a x).flatMap (fun u =>
            (costs d fuel b t).map (fun v => u + v + a.length))
        else []))

theorem costs_sound {d : Distance} {fuel : Nat} {s : List Nat} {t c : Nat}
    (h : c ∈ costs d fuel s t) : TreeCost d s t c := by
  induction fuel generalizing s t c with
  | zero => simp [costs] at h
  | succ fuel ih =>
    rw [costs, List.mem_append] at h
    rcases h with base | merge
    · split at base
      · rename_i eq
        have hex : c = 0 := by simpa using base
        subst c
        exact ⟨[t], eq.symm ▸ List.Perm.refl _, Build.single t⟩
      · simp at base
    · rw [List.mem_flatMap] at merge
      obtain ⟨⟨a,b⟩, part, rest⟩ := merge
      rw [List.mem_flatMap] at rest
      obtain ⟨x, _, rest⟩ := rest
      split at rest
      · rename_i jump
        rw [List.mem_flatMap] at rest
        obtain ⟨u, hu, rest⟩ := rest
        rw [List.mem_map] at rest
        obtain ⟨v, hv, rfl⟩ := rest
        obtain ⟨a', ha', treeA⟩ := ih hu
        obtain ⟨b', hb', treeB⟩ := ih hv
        have jump' : d x t = a'.length := jump.trans ha'.length_eq.symm
        refine ⟨a' ++ b', (ha'.append hb').trans (splits_sound part), ?_⟩
        rw [← ha'.length_eq]
        exact Build.join treeA treeB jump'
      · simp at rest

private theorem costs_complete_build {d : Distance} {leaves : List Nat} {t c : Nat}
    (tree : Build d leaves t c) {fuel : Nat} {s : List Nat} (perm : leaves.Perm s)
    (uniq : s.Nodup) (cap : s.length ≤ fuel) : c ∈ costs d fuel s t := by
  induction tree generalizing fuel s with
  | single t =>
    have eq := List.perm_singleton.mp perm.symm
    subst s
    cases fuel with
    | zero => simp at cap
    | succ fuel => simp [costs]
  | @join a b x y u v ta tb jump ihA ihB =>
    obtain ⟨aa,bb,part,pa,pb⟩ := split_permutations uniq perm
    have both := (splits_sound part).symm.nodup uniq
    have ua : aa.Nodup := both.sublist (List.sublist_append_left aa bb)
    have ub : bb.Nodup := both.sublist (List.sublist_append_right aa bb)
    have na : 0 < a.length := List.length_pos_of_mem ta.root_mem
    have nb : 0 < b.length := List.length_pos_of_mem tb.root_mem
    have la := pa.length_eq
    have lb := pb.length_eq
    have sz := perm.length_eq
    simp only [List.length_append] at sz
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hu := ihA pa ua (by omega : aa.length ≤ fuel)
      have hv := ihB pb ub (by omega : bb.length ≤ fuel)
      have hx := pa.mem_iff.mp ta.root_mem
      have j : d x y = aa.length := jump.trans la
      rw [costs, List.mem_append]
      right
      rw [List.mem_flatMap]
      refine ⟨(aa,bb),part,?_⟩
      simp only [List.mem_flatMap, Prod.fst, Prod.snd]
      refine ⟨x,hx,?_⟩
      simp only [if_pos j, List.mem_flatMap, List.mem_map]
      exact ⟨u,hu,v,hv,by rw [← la]⟩

theorem costs_exact {d : Distance} {s : List Nat} {t c : Nat} (uniq : s.Nodup) :
    c ∈ costs d s.length s t ↔ TreeCost d s t c := by
  constructor
  · exact costs_sound
  · rintro ⟨_, perm, tree⟩
    exact costs_complete_build tree perm uniq (Nat.le_refl _)

structure Pile where
  support : List Nat
  root : Nat
  weight : Nat

def Pile.single (v : Nat) : Pile := ⟨[v], v, 0⟩

def Pile.into (a b : Pile) : Pile :=
  ⟨a.support ++ b.support, b.root, a.weight + b.weight + a.support.length⟩

def Pile.Built (d : Distance) (p : Pile) : Prop := Build d p.support p.root p.weight

/-- Legal plays keep occupied piles in an unordered list. A pile records its
original cups and the cost of their prior moves, while legality uses only its
root and size. -/
inductive Play (d : Distance) : List Pile → List Pile → Nat → Prop
  | done (p : List Pile) : Play d p p 0
  | reorder {p q z : List Pile} {c : Nat} :
    p.Perm q → Play d q z c → Play d p z c
  | move {a b : Pile} {rest z : List Pile} {c : Nat} :
    a.root ≠ b.root → 0 < a.support.length → 0 < b.support.length →
    d a.root b.root = a.support.length → Play d (a.into b :: rest) z c →
    Play d (a :: b :: rest) z (a.support.length + c)

theorem Play.trans {d : Distance} {a b c : List Pile} {u v : Nat}
    (one : Play d a b u) (two : Play d b c v) : Play d a c (u + v) := by
  induction one with
  | done => simpa using two
  | reorder perm _ ih => exact .reorder perm (ih two)
  | move ne sa sb jump _ ih =>
    rw [Nat.add_assoc]
    exact .move ne sa sb jump (ih two)

theorem Play.frame {d : Distance} {a b : List Pile} {c : Nat} (play : Play d a b c)
    (passive : List Pile) : Play d (a ++ passive) (b ++ passive) c := by
  induction play with
  | done => exact .done _
  | reorder perm _ ih => exact .reorder (perm.append_right _) ih
  | move ne sa sb jump _ ih => exact .move ne sa sb jump ih

theorem Play.preserve {d : Distance} {a b : List Pile} {c : Nat} (play : Play d a b c)
    (start : ∀ p ∈ a, p.Built d) : ∀ p ∈ b, p.Built d := by
  induction play with
  | done => exact start
  | reorder perm _ ih => exact ih (fun p hp => start p (perm.mem_iff.mpr hp))
  | @move u v rest _ _ _ _ _ jump _ ih =>
    apply ih
    intro p hp
    rcases List.mem_cons.mp hp with eq | hr
    · subst p
      exact Build.join (start u (by simp)) (start v (by simp)) jump
    · exact start p (by simp [hr])

theorem Play.mass {d : Distance} {a b : List Pile} {c : Nat} (play : Play d a b c) :
    (a.flatMap Pile.support).Perm (b.flatMap Pile.support) := by
  induction play with
  | done => exact List.Perm.refl _
  | reorder perm _ ih => exact (List.Perm.flatMap_right _ perm).trans ih
  | move _ _ _ _ _ ih => simpa only [List.flatMap_cons, Pile.into, List.append_assoc] using ih

def recorded (p : List Pile) : Nat := (p.map Pile.weight).sum

private theorem recorded_perm {a b : List Pile} (h : a.Perm b) : recorded a = recorded b := by
  unfold recorded
  induction h with
  | nil => rfl
  | cons p _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ia ib => exact ia.trans ib

theorem Play.weight {d : Distance} {a b : List Pile} {c : Nat} (play : Play d a b c) :
    recorded b = recorded a + c := by
  induction play with
  | done => simp
  | reorder perm _ ih => rw [ih, recorded_perm perm]
  | move _ _ _ _ _ ih =>
    rw [ih]
    simp only [recorded, List.map_cons, List.sum_cons, Pile.into]
    omega

private theorem start_mass (s : List Nat) :
    (s.map Pile.single).flatMap Pile.support = s := by
  induction s with
  | nil => rfl
  | cons _ _ ih => simp [Pile.single, ih]

private theorem start_weight (s : List Nat) : recorded (s.map Pile.single) = 0 := by
  induction s with
  | nil => rfl
  | cons x rest ih =>
    change (Pile.single x).weight + recorded (rest.map Pile.single) = 0
    rw [ih]
    rfl

theorem Build.play {d : Distance} {s : List Nat} {t c : Nat}
    (tree : Build d s t c) (distinct : s.Nodup) :
    Play d (s.map Pile.single) [⟨s,t,c⟩] c := by
  induction tree with
  | single => exact .done _
  | @join a b x y u v src dst jump ia ib =>
    have ua := distinct.sublist (List.sublist_append_left a b)
    have ub := distinct.sublist (List.sublist_append_right a b)
    let A : Pile := ⟨a,x,u⟩
    let B : Pile := ⟨b,y,v⟩
    have stepA : Play d (a.map Pile.single ++ b.map Pile.single) ([A] ++ b.map Pile.single) u :=
      (ia ua).frame _
    have stepB : Play d (b.map Pile.single ++ [A]) ([B] ++ [A]) v := (ib ub).frame _
    have flipA : ([A] ++ b.map Pile.single).Perm (b.map Pile.single ++ [A]) := List.perm_append_comm
    have flipB : ([B] ++ [A]).Perm [A,B] := List.Perm.swap _ _ _
    have ne : A.root ≠ B.root := by
      intro eq
      change x = y at eq
      exact disjoint_of_append_nodup distinct x src.root_mem (eq ▸ dst.root_mem)
    have merge : Play d [A,B] [A.into B] a.length := by
      rw [← Nat.add_zero a.length]
      exact .move ne (List.length_pos_of_mem src.root_mem) (List.length_pos_of_mem dst.root_mem) jump (.done _)
    rw [List.map_append]
    simpa only [A,B,Pile.into,Nat.add_assoc] using
      stepA.trans ((Play.reorder flipA stepB).trans (Play.reorder flipB merge))

def PlayCost (d : Distance) (s : List Nat) (t c : Nat) : Prop :=
  ∃ final : Pile, final.root = t ∧ Play d (s.map Pile.single) [final] c

theorem tree_iff_play {d : Distance} {s : List Nat} {t c : Nat} (uniq : s.Nodup) :
    TreeCost d s t c ↔ PlayCost d s t c := by
  constructor
  · rintro ⟨order, perm, tree⟩
    exact ⟨⟨order,t,c⟩, rfl, .reorder (perm.symm.map Pile.single) (tree.play (perm.symm.nodup uniq))⟩
  · rintro ⟨final, rfl, play⟩
    have mass := play.mass
    rw [start_mass] at mass
    have perm : final.support.Perm s := by simpa using mass.symm
    have w := play.weight
    rw [start_weight, Nat.zero_add] at w
    have exactWeight : final.weight = c := by simpa [recorded] using w
    have start : ∀ p ∈ s.map Pile.single, p.Built d := by
      intro p hp
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      exact Build.single x
    have bt := play.preserve start final (by simp)
    exact ⟨final.support, perm, exactWeight ▸ bt⟩

theorem exact_play_cost {d : Distance} {s : List Nat} {t c : Nat} (uniq : s.Nodup) :
    c ∈ costs d s.length s t ↔ PlayCost d s t c := (costs_exact uniq).trans (tree_iff_play uniq)

def optimum? (d : Distance) (s : List Nat) (t : Nat) : Option Nat :=
  (costs d s.length s t).min?

theorem optimum_exact {d : Distance} {s : List Nat} {t c : Nat} (uniq : s.Nodup) :
    optimum? d s t = some c ↔ PlayCost d s t c ∧ ∀ k, PlayCost d s t k → c ≤ k := by
  simp only [optimum?, List.min?_eq_some_iff', exact_play_cost uniq]

/-- This recurrence replaces the attainable weights of either child by its own
optimum before adding the weights. The list contains one weight per eligible
split and sender root. A table can cache its minima by support and root. -/
def candidates (d : Distance) : Nat → List Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, s, t =>
    (if s = [t] then [0] else []) ++
      (splits s).flatMap (fun (a,b) => a.flatMap (fun x =>
        if d x t = a.length then
          match (candidates d fuel a x).min?, (candidates d fuel b t).min? with
          | some u, some v => [u + v + a.length]
          | _, _ => []
        else []))

private theorem candidates_sound {d : Distance} {fuel : Nat} {s : List Nat} {t c : Nat}
    (h : c ∈ candidates d fuel s t) : c ∈ costs d fuel s t := by
  induction fuel generalizing s t c with
  | zero => simp [candidates] at h
  | succ fuel ih =>
    rw [candidates, List.mem_append] at h
    rw [costs, List.mem_append]
    rcases h with base | merge
    · exact Or.inl base
    · right
      rw [List.mem_flatMap] at merge ⊢
      obtain ⟨⟨a,b⟩, hs, branch⟩ := merge
      refine ⟨(a,b),hs,?_⟩
      rw [List.mem_flatMap] at branch ⊢
      obtain ⟨x, hx, branch⟩ := branch
      refine ⟨x,hx,?_⟩
      split at branch
      · rename_i jump
        simp only [if_pos jump, List.mem_flatMap, List.mem_map]
        split at branch
        · rename_i u v ua vb
          have eq : c = u + v + a.length := by simpa using branch
          exact ⟨u, ih (List.min?_eq_some_iff'.mp ua).1,
            v, ih (List.min?_eq_some_iff'.mp vb).1, eq.symm⟩
        · simp at branch
      · simp at branch

private theorem minimum_le {s : List Nat} {v : Nat} (h : v ∈ s) :
    ∃ u, s.min? = some u ∧ u ≤ v := by
  cases eq : s.min? with
  | none => simpa [eq] using List.isSome_min?_of_mem h
  | some u => exact ⟨u, rfl, (List.min?_eq_some_iff'.mp eq).2 v h⟩

private theorem candidates_dominate {d : Distance} {fuel : Nat} {s : List Nat} {t c : Nat}
    (h : c ∈ costs d fuel s t) : ∃ k ∈ candidates d fuel s t, k ≤ c := by
  induction fuel generalizing s t c with
  | zero => simp [costs] at h
  | succ fuel ih =>
    rw [costs, List.mem_append] at h
    rcases h with base | merge
    · refine ⟨c, ?_, Nat.le_refl c⟩
      exact List.mem_append.mpr (Or.inl base)
    · rw [List.mem_flatMap] at merge
      obtain ⟨⟨a,b⟩, hs, branch⟩ := merge
      rw [List.mem_flatMap] at branch
      obtain ⟨x, hx, branch⟩ := branch
      split at branch
      · rename_i jump
        rw [List.mem_flatMap] at branch
        obtain ⟨u, hu, rest⟩ := branch
        rw [List.mem_map] at rest
        obtain ⟨v, hv, rfl⟩ := rest
        obtain ⟨u', gotA, lu⟩ := ih hu
        obtain ⟨v', gotB, lv⟩ := ih hv
        obtain ⟨uMin, minA, lA⟩ := minimum_le gotA
        obtain ⟨vMin, minB, lB⟩ := minimum_le gotB
        refine ⟨uMin + vMin + a.length, ?_, by omega⟩
        rw [candidates, List.mem_append]
        right
        rw [List.mem_flatMap]
        refine ⟨(a,b),hs,?_⟩
        simp only [List.mem_flatMap, Prod.fst, Prod.snd]
        exact ⟨x,hx,by simp [jump,minA,minB]⟩
      · simp at branch

theorem min_recurrence {d : Distance} {fuel : Nat} {s : List Nat} {t : Nat} :
    (candidates d fuel s t).min? = (costs d fuel s t).min? := by
  cases hm : (candidates d fuel s t).min? with
  | none =>
    cases hc : (costs d fuel s t).min? with
    | none => rfl
    | some v =>
      obtain ⟨u, hu, _⟩ := candidates_dominate (List.min?_eq_some_iff'.mp hc).1
      have contradiction := List.isSome_min?_of_mem hu
      simp [hm] at contradiction
  | some u =>
    have umin := List.min?_eq_some_iff'.mp hm
    symm
    apply List.min?_eq_some_iff'.mpr
    refine ⟨candidates_sound umin.1, ?_⟩
    intro v hv
    obtain ⟨w, hw, bound⟩ := candidates_dominate hv
    exact Nat.le_trans (umin.2 _ hw) bound

theorem minimum_play_cost {d : Distance} {s : List Nat} {t c : Nat} (uniq : s.Nodup) :
    (candidates d s.length s t).min? = some c ↔
      PlayCost d s t c ∧ ∀ k, PlayCost d s t k → c ≤ k := by
  rw [min_recurrence]
  exact optimum_exact uniq

end ExactCupCost

#print axioms ExactCupCost.costs_exact
#print axioms ExactCupCost.exact_play_cost
#print axioms ExactCupCost.optimum_exact
#print axioms ExactCupCost.minimum_play_cost
