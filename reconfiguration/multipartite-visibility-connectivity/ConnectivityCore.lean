import Std

namespace ConnectivityCore

variable {V I : Type} [DecidableEq V]

private theorem subset_length {xs ys : List V} (dup : xs.Nodup)
    (subset : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have fresh := (List.nodup_cons.mp dup).1
    have rest := (List.nodup_cons.mp dup).2
    have mem : x ∈ ys := subset x (by simp)
    have sub : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun h => fresh (h ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (subset y (by simp [hy]))
    have le := ih rest sub
    rw [List.length_erase_of_mem mem] at le
    have pos : 0 < ys.length := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

omit [DecidableEq V] in
private theorem append_nodup {xs ys : List V} (a : xs.Nodup) (b : ys.Nodup)
    (disjoint : ∀ x ∈ xs, x ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact b
  | cons x xs ih =>
    rcases List.nodup_cons.mp a with ⟨fresh, rest⟩
    refine List.nodup_cons.mpr ⟨?_, ih rest (fun x hx => disjoint x (by simp [hx]))⟩
    change x ∉ xs ++ ys
    exact fun h => (List.mem_append.mp h).elim fresh (disjoint x (by simp))

/-- If both lists lie in the deleted set, their lengths together cannot
exceed the number deleted plus a bound on their overlap. -/
theorem boundary_count {xs ys deleted overlap : List V} (left : xs.Nodup) (right : ys.Nodup)
    (dl : ∀ x ∈ xs, x ∈ deleted) (dr : ∀ x ∈ ys, x ∈ deleted)
    (common : ∀ x ∈ xs, x ∈ ys → x ∈ overlap) :
    xs.length + ys.length ≤ deleted.length + overlap.length := by
  let apart := ys.filter (fun x => !decide (x ∈ xs))
  let shared := ys.filter (fun x => decide (x ∈ xs))
  have disjoint : ∀ x ∈ xs, x ∉ apart := by
    intro x hx ha
    have other := (List.mem_filter.mp ha).2
    simp [hx] at other
  have hApart : apart.Nodup := right.sublist List.filter_sublist
  have hShared : shared.Nodup := right.sublist List.filter_sublist
  have unionBound : (xs ++ apart).length ≤ deleted.length := by
    apply subset_length (append_nodup left hApart disjoint)
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact dl x h
    · exact dr x (List.mem_filter.mp h).1
  have commonBound : shared.length ≤ overlap.length := by
    apply subset_length hShared
    intro x h
    have test := List.mem_filter.mp h
    exact common x (of_decide_eq_true test.2) test.1
  have plen := (List.filter_append_perm (fun x => decide (x ∈ xs)) ys).length_eq
  change (shared ++ apart).length = ys.length at plen
  simp only [List.length_append] at plen unionBound
  omega

inductive Walk (edge : I → I → Prop) : I → I → Prop
  | nil (i : I) : Walk edge i i
  | cons {i j k : I} : edge i j → Walk edge j k → Walk edge i k

variable (reach : V → V → Prop) (deleted : List V)

/-- An overlap of size more than `deleted.length + 2` contains a surviving
vertex in both local components when each component misses at most one survivor. -/
theorem overlap_glues {B : I → V → Prop} {root : I → V} {exception : I → V}
    (symm : ∀ {x y}, reach x y → reach y x)
    (trans : ∀ {x y z}, reach x y → reach y z → reach x z)
    (localReach : ∀ i x, B i x → x ∉ deleted → x ≠ exception i → reach (root i) x)
    {i j : I} {overlap : List V} (unique : overlap.Nodup)
    (membership : ∀ x ∈ overlap, B i x ∧ B j x)
    (size : deleted.length + 2 < overlap.length) : reach (root i) (root j) := by
  have available : ∃ x ∈ overlap, x ∉ exception i :: exception j :: deleted := by
    apply Classical.byContradiction
    intro h
    have bound := subset_length unique (ys := exception i :: exception j :: deleted) (by
      intro x hx
      exact Classical.byContradiction fun hx' => h ⟨x, hx, hx'⟩)
    simp only [List.length_cons] at bound
    omega
  obtain ⟨x, hx, hz⟩ := available
  have good : x ≠ exception i ∧ x ≠ exception j ∧ x ∉ deleted := by
    simpa only [List.mem_cons, not_or] using hz
  exact trans (localReach i x (membership x hx).1 good.2.2 good.1)
    (symm (localReach j x (membership x hx).2 good.2.2 good.2.1))

omit [DecidableEq V] in
theorem walk_glues {edge : I → I → Prop} {root : I → V}
    (refl : ∀ x, reach x x) (trans : ∀ {x y z}, reach x y → reach y z → reach x z)
    (step : ∀ {i j}, edge i j → reach (root i) (root j)) {i j : I} (walk : Walk edge i j) :
    reach (root i) (root j) := by
  induction walk with
  | nil i => exact refl (root i)
  | cons h _ ih => exact trans (step h) ih

/-- Every edge between regular vertices lies in a block. If its endpoints
both survive, some endpoint belongs to the common connected region. -/
theorem regular_neighbor_joins {B : I → V → Prop} {core : V → Prop}
    {next : V → V → Prop} {exception : I → V}
    (blocks : ∀ x y, next x y → ∃ i, B i x ∧ B i y)
    (localReach : ∀ i x, B i x → x ∉ deleted → x ≠ exception i → core x)
    (closed : ∀ x y, next x y → x ∉ deleted → core y → core x)
    {x y : V} (edge : next x y) (ne : x ≠ y) (hx : x ∉ deleted) (hy : y ∉ deleted) : core x := by
  obtain ⟨i, inX, inY⟩ := blocks x y edge
  by_cases same : x = exception i
  · exact closed x y edge hx (localReach i y inY hy (by intro h; exact ne (same.trans h.symm)))
  · exact localReach i x inX hx same

/-- Two surviving regular vertices outside the common component would require
too many deleted neighbours if their regular neighbourhoods are large and
intersect in at most `shared` vertices. -/
theorem at_most_one_outside {next : V → V → Prop} {core : V → Prop}
    (joined : ∀ x y, next x y → x ∉ deleted → y ∉ deleted → core x)
    (neighbors : V → List V) (distinct : ∀ x, (neighbors x).Nodup)
    (adjacent : ∀ x y, y ∈ neighbors x → next x y)
    (lower shared : Nat) (many : ∀ x, lower ≤ (neighbors x).length)
    (intersect : ∀ x y, x ≠ y → ∃ common : List V, common.length ≤ shared ∧
      ∀ z ∈ neighbors x, z ∈ neighbors y → z ∈ common)
    (small : deleted.length + shared < 2 * lower)
    {x y : V} (sx : x ∉ deleted) (sy : y ∉ deleted) (cx : ¬ core x) (cy : ¬ core y) :
    x = y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨common, card, overlap⟩ := intersect x y ne
  have dx : ∀ z ∈ neighbors x, z ∈ deleted := by
    intro z hz
    exact Classical.byContradiction fun live => cx (joined x z (adjacent x z hz) sx live)
  have dy : ∀ z ∈ neighbors y, z ∈ deleted := by
    intro z hz
    exact Classical.byContradiction fun live => cy (joined y z (adjacent y z hz) sy live)
  have cut := boundary_count (distinct x) (distinct y) dx dy overlap
  have lx := many x
  have ly := many y
  omega

/-- If there is at most one surviving vertex outside a component and every
vertex has more neighbours than there are deletions, the component is spanning. -/
theorem finish {core : V → Prop} {edge : V → V → Prop}
    (closed : ∀ x y, edge x y → x ∉ deleted → core y → core x)
    (unique : ∀ x y, x ∉ deleted → y ∉ deleted → ¬ core x → ¬ core y → x = y)
    (large : ∀ x, ∃ ns : List V, ns.Nodup ∧ deleted.length < ns.length ∧
      ∀ y ∈ ns, x ≠ y ∧ edge x y)
    {x : V} (live : x ∉ deleted) : core x := by
  apply Classical.byContradiction
  intro outside
  obtain ⟨ns, nodup, card, rule⟩ := large x
  have short : ns.length ≤ deleted.length := by
    apply subset_length nodup
    intro y hy
    exact Classical.byContradiction fun succeeds =>
      (rule y hy).1 (unique x y live succeeds outside (fun inner =>
        outside (closed x y (rule y hy).2 live inner)))
  omega

end ConnectivityCore

#print axioms ConnectivityCore.overlap_glues
#print axioms ConnectivityCore.at_most_one_outside
#print axioms ConnectivityCore.finish
