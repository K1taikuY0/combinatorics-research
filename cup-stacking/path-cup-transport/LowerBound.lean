import Std

namespace PathCupTransport.Lower

/-- Distance along the path, with vertices numbered by natural numbers. -/
def distance (x y : Nat) : Nat := x - y + (y - x)

theorem distance_triangle (x y z : Nat) : distance x z ≤ distance x y + distance y z := by
  unfold distance
  omega

/-- The contribution of one cup, labelled by its original vertex. -/
def level (x p : Nat) : Nat := Nat.log2 (1 + distance x p)

def potential (labels : List Nat) (p : Nat) : Nat := (labels.map (fun x => level x p)).sum

private theorem subset_length {xs ys : List Nat} (unique : xs.Nodup)
    (inclusion : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    have hit : x ∈ ys := inclusion x (by simp)
    have within : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (inclusion y (by simp [hy]))
    have bound := ih rest within
    rw [List.length_erase_of_mem hit] at bound
    have positive := List.length_pos_of_mem hit
    simp only [List.length_cons]
    omega

private theorem shell_length (labels : List Nat) (unique : labels.Nodup) (p k : Nat) :
    (labels.filter (fun x => decide (level x p < k))).length ≤ 2 * 2 ^ k := by
  let window := fun x => decide (level x p < k)
  let radius := 2 ^ k
  let first := p - radius
  let points := List.range' first (2 * radius)
  have fit : ∀ x ∈ labels.filter window, x ∈ points := by
    intro x hx
    have threshold : level x p < k := of_decide_eq_true (List.mem_filter.mp hx).2
    have pos : 1 + distance x p ≠ 0 := by omega
    have d : 1 + distance x p < radius := (Nat.log2_lt pos).mp threshold
    have lower : first ≤ x := by
      unfold first
      unfold distance at d
      omega
    have upper : x < first + 2 * radius := by
      unfold first
      unfold distance at d
      omega
    apply List.mem_range'.mpr
    exact ⟨x - first, by omega, by simp; omega⟩
  have small := subset_length (unique.sublist List.filter_sublist) fit
  simpa only [points, List.length_range', radius, window] using small

private def credit (labels : List Nat) (p k : Nat) : Nat :=
  (labels.map (fun x => k - level x p)).sum

private theorem credit_succ (labels : List Nat) (p k : Nat) :
    credit labels p (k + 1) = credit labels p k +
      (labels.filter (fun x => decide (level x p < k + 1))).length := by
  induction labels with
  | nil => rfl
  | cons x xs ih =>
    have add : k + 1 - level x p = k - level x p +
        (if level x p < k + 1 then 1 else 0) := by split <;> omega
    by_cases below : level x p < k + 1
    · simp only [credit, List.map_cons, List.sum_cons, List.filter_cons, below,
        decide_true, ite_true, List.length_cons] at *
      omega
    · simp only [credit, List.map_cons, List.sum_cons, List.filter_cons, below,
        decide_false, Bool.false_eq_true, ite_false] at *
      omega

private theorem credit_bound (labels : List Nat) (unique : labels.Nodup) (p k : Nat) :
    credit labels p k + 4 ≤ 4 * 2 ^ k := by
  induction k with
  | zero =>
    have zero : credit labels p 0 = 0 := by
      clear unique
      induction labels with
      | nil => rfl
      | cons x xs ih => simpa [credit] using ih
    simp [zero]
  | succ k ih =>
    have shell := shell_length labels unique p (k + 1)
    rw [credit_succ]
    rw [Nat.pow_succ] at shell ⊢
    omega

private theorem potential_mono (labels : List Nat) (u v m : Nat) (positive : 0 < m)
    (near : distance u v ≤ m) :
    potential labels v ≤ potential labels u + labels.length + credit labels u (Nat.log2 m) := by
  have single (x : Nat) : level x v ≤ 1 + level x u + (Nat.log2 m - level x u) := by
    let B := max (level x u) (Nat.log2 m)
    have aPos : 1 + distance x u ≠ 0 := by omega
    have bPos : 1 + distance x v ≠ 0 := by omega
    have old : 1 + distance x u < 2 ^ (B + 1) :=
      (Nat.log2_lt aPos).mp (Nat.lt_succ_of_le (Nat.le_max_left ..))
    have step : m < 2 ^ (B + 1) :=
      (Nat.log2_lt (by omega : m ≠ 0)).mp (Nat.lt_succ_of_le (Nat.le_max_right ..))
    have change : 1 + distance x v < 2 ^ (B + 2) := by
      rw [show B + 2 = (B + 1) + 1 by omega, Nat.pow_succ]
      have triangle := distance_triangle x u v
      omega
    have finish : level x v < B + 2 := (Nat.log2_lt bPos).mpr change
    unfold B at finish
    rw [Nat.max_def] at finish
    split at finish <;> omega
  induction labels with
  | nil => simp [potential, credit]
  | cons x xs ih =>
    have term := single x
    simp only [potential, credit, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- Moving a pile of distinct cups a distance equal to its size increases the
floor-log potential of those cups by at most five times the move weight. -/
theorem move_bound (labels : List Nat) (unique : labels.Nodup) (u v : Nat)
    (positive : 0 < labels.length) (step : distance u v = labels.length) :
    potential labels v ≤ potential labels u + 5 * labels.length := by
  have increase := potential_mono labels u v labels.length positive (Nat.le_of_eq step)
  have creditLimit := credit_bound labels unique u (Nat.log2 labels.length)
  have power := Nat.log2_self_le (show labels.length ≠ 0 by omega)
  omega

/-- When all these original cups reach one target, their floor-log potential
is at least `n * log2 n - 4*n`, for `n = labels.length`. -/
theorem target_bound (labels : List Nat) (unique : labels.Nodup) (target : Nat) :
    labels.length * Nat.log2 labels.length ≤ potential labels target + 4 * labels.length := by
  have combined (k : Nat) : labels.length * k ≤ potential labels target + credit labels target k := by
    clear unique
    induction labels with
    | nil => simp [potential, credit]
    | cons x xs ih =>
      simp only [potential, credit, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
        Nat.one_mul] at *
      omega
  by_cases zero : labels.length = 0
  · simp [zero]
  · have creditLimit := credit_bound labels unique target (Nat.log2 labels.length)
    have size := Nat.log2_self_le zero
    have joint := combined (Nat.log2 labels.length)
    omega

abbrev Placement := Nat → Nat

def onVertex (labels : List Nat) (placed : Placement) (u : Nat) : List Nat :=
  labels.filter (fun x => decide (placed x = u))

def relocate (placed : Placement) (u v : Nat) : Placement :=
  fun x => if placed x = u then v else placed x

def placementPotential (labels : List Nat) (placed : Placement) : Nat :=
  (labels.map (fun x => level x (placed x))).sum

private theorem placement_balance (labels : List Nat) (placed : Placement) (u v : Nat) :
    placementPotential labels (relocate placed u v) + potential (onVertex labels placed u) u =
    placementPotential labels placed + potential (onVertex labels placed u) v := by
  induction labels with
  | nil => rfl
  | cons x xs ih =>
    by_cases selected : placed x = u
    · simp only [placementPotential, potential, relocate, onVertex, List.map_cons, List.sum_cons,
        List.filter_cons, selected, decide_true, ite_true] at ih ⊢
      omega
    · simp only [placementPotential, potential, relocate, onVertex, List.map_cons, List.sum_cons,
        List.filter_cons, selected, decide_false, Bool.false_eq_true, ite_false] at ih ⊢
      omega

/-- A history starts with one cup at each original vertex. Moves send every
cup at `u` to an occupied `v`, at distance equal to the number sent. -/
inductive Play (labels : List Nat) : Placement → Nat → Prop
  | start : Play labels id 0
  | step {placed : Placement} {weight u v : Nat} :
    Play labels placed weight →
    0 < (onVertex labels placed u).length →
    (∃ cup ∈ labels, placed cup = v) →
    distance u v = (onVertex labels placed u).length →
    Play labels (relocate placed u v) (weight + (onVertex labels placed u).length)

private theorem initial_potential (labels : List Nat) : placementPotential labels id = 0 := by
  induction labels with
  | nil => rfl
  | cons x xs ih =>
    simp only [placementPotential, List.map_cons, List.sum_cons, id_eq, level, distance,
      Nat.sub_self, Nat.add_zero] at *
    have logOne : Nat.log2 1 = 0 := by
      simpa only [Nat.pow_zero] using (Nat.log2_two_pow (n := 0))
    simpa only [logOne, Nat.zero_add] using ih

theorem placement_bound {labels : List Nat} (unique : labels.Nodup)
    {placed : Placement} {weight : Nat} (play : Play labels placed weight) :
    placementPotential labels placed ≤ 5 * weight := by
  induction play with
  | start => simp [initial_potential]
  | @step placed weight u v earlier positive occupied exactDist ih =>
    have distinct : (onVertex labels placed u).Nodup := unique.sublist List.filter_sublist
    have increase := move_bound (onVertex labels placed u) distinct u v positive exactDist
    have unchanged := placement_balance labels placed u v
    omega

private theorem at_destination {labels : List Nat} {placed : Placement} {target : Nat}
    (arrival : ∀ cup ∈ labels, placed cup = target) :
    placementPotential labels placed = potential labels target := by
  induction labels with
  | nil => rfl
  | cons x xs ih =>
    have head := arrival x (List.mem_cons_self ..)
    have tail := ih (fun y hy => arrival y (List.mem_cons_of_mem _ hy))
    simp only [placementPotential, potential, List.map_cons, List.sum_cons] at *
    rw [head, tail]

/-- Uniform lower bound from literal cup histories on a path. Every successful
history of total weight `weight` satisfies `n log₂ n ≤ 5 weight + 4n`. -/
theorem successful_play_bound {labels : List Nat} (unique : labels.Nodup)
    {placed : Placement} {weight target : Nat} (play : Play labels placed weight)
    (arrival : ∀ cup ∈ labels, placed cup = target) :
    labels.length * Nat.log2 labels.length ≤ 5 * weight + 4 * labels.length := by
  have movable := placement_bound unique play
  have finalState := at_destination arrival
  have finalCost := target_bound labels unique target
  omega

end PathCupTransport.Lower

#print axioms PathCupTransport.Lower.move_bound
#print axioms PathCupTransport.Lower.target_bound
#print axioms PathCupTransport.Lower.successful_play_bound
