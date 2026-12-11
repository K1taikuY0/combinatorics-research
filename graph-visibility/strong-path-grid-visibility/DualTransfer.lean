import StrongGrid
import DualFinite

namespace StrongGrid

open DualGridFinite

def stripPoint (axis : Fin k) (x y : Nat) : Point k :=
  fun i => if i = axis then y else x

private theorem dist_eq_gap (a b : Nat) : dist a b = gap a b := by
  unfold dist gap
  omega

private theorem exists_other {k : Nat} (many : 2 ≤ k) (axis : Fin k) :
    ∃ i : Fin k, i ≠ axis := by
  let zero : Fin k := ⟨0, by omega⟩
  by_cases h : zero = axis
  · refine ⟨⟨1,by omega⟩, ?_⟩
    intro eq
    have oneZero := congrArg Fin.val (eq.trans h.symm)
    simp [zero] at oneZero
  · exact ⟨zero,h⟩

private theorem stripInside {width : Point k} {axis : Fin k} {x y : Nat}
    (vertical : y < width axis) (horizontal : ∀ i, i ≠ axis → x < width i) :
    Inside width (stripPoint axis x y) := by
  intro i
  by_cases h : i = axis
  · subst i
    simpa [stripPoint] using vertical
  · simpa [stripPoint,h] using horizontal i h

private theorem strip_tight {axis : Fin k} {i d a b : Nat}
    (coordinate : ∃ j : Fin k, j ≠ axis) (near : gap a b ≤ d) :
    Tight (stripPoint axis i a) (stripPoint axis (i+d) b) d := by
  have eq : dist i (i+d) = d := by unfold dist; omega
  constructor
  · intro j
    by_cases h : j = axis
    · subst j
      simpa [stripPoint, dist_eq_gap] using near
    · simp [stripPoint,h,eq]
  · obtain ⟨j,h⟩ := coordinate
    exact ⟨j,by simp [stripPoint,h,eq]⟩

private theorem unique_tight {x y : Point k} {d e : Nat} (a : Tight x y d) (b : Tight x y e) : d=e := by
  obtain ⟨i, hi⟩ := a.2
  obtain ⟨j, hj⟩ := b.2
  have le := b.1 i
  have ge := a.1 j
  omega

private theorem strip_forced {width : Point k} {axis : Fin k} {i d a b : Nat}
    {route : Nat → Point k}
    (sched : Schedule width (stripPoint axis i a) (stripPoint axis (i+d) b) d route)
    {j : Nat} (jbound : j ≤ d) : route j = stripPoint axis (i+j) (route j axis) := by
  funext h
  by_cases haxis : h = axis
  · subst h
    simp [stripPoint]
  · have ends := schedule_coord_bound sched h jbound
    simp [stripPoint,haxis] at ends ⊢
    omega

private theorem axis_walk {axis : Fin k} {width : Point k}
    (color : Point k → Nat) {i d a b c : Nat} {route : Nat → Point k}
    (sched : Schedule width (stripPoint axis i a) (stripPoint axis (i+d) b) d route)
    (avoid : ∀ j, 0 < j → j < d → color (route j) ≠ c) (dpos : 0 < d) :
    LaneWalk (width axis) c a
      ((List.range' (i+1) (d-1)).map (line (width axis) (fun x y => color (stripPoint axis x y)))) b := by
  let tab := line (width axis) (fun x y => color (stripPoint axis x y))
  have suffix (left steps : Nat) (within : left+steps+1 = d) :
      LaneWalk (width axis) c (route left axis) ((List.range' (i+left+1) steps).map tab) b := by
    induction steps generalizing left with
    | zero =>
      change LaneWalk (width axis) c (route left axis) [] b
      have last : route (left+1) axis = b := by
        have atEnd := congrFun sched.2.1 axis
        rw [show left+1=d by omega]
        simpa [stripPoint] using atEnd
      have near := sched.2.2.2 left (by omega) axis
      rw [last] at near
      unfold Near at near
      apply LaneWalk.last
      unfold gap
      omega
    | succ n ih =>
      rw [List.range'_succ, List.map_cons]
      let mid := route (left+1) axis
      have good : mid < width axis := sched.2.2.1 (left+1) (by omega) axis
      have near := sched.2.2.2 left (by omega) axis
      unfold Near at near
      have nogap : gap (route left axis) mid ≤ 1 := by unfold gap; dsimp [mid]; omega
      have clean : cell (tab (i+left+1)) mid ≠ c := by
        have exact := strip_forced sched (j := left+1) (by omega)
        have avoid' := avoid (left+1) (by omega) (by omega)
        change color (route (left+1)) ≠ c at avoid'
        dsimp only [tab]
        rw [cell_line good]
        dsimp only [mid]
        rw [exact] at avoid'
        simpa only [Nat.add_assoc] using avoid'
      apply LaneWalk.next good nogap clean
      simpa [mid, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (left+1) (by omega)
  have initial := suffix 0 (d-1) (by omega)
  have first := congrFun sched.1 axis
  simpa [tab, first, stripPoint] using initial

/-- Extract the synchronized five-row restriction from any dual coloring.
The distinguished axis is the only one that is allowed to have width below
five. A shortest path for any horizontal-dominant pair stays synchronized. -/
theorem strip_horizontal {width : Point k} (axis : Fin k) (dimension : 2 ≤ k)
    (wide : ∀ j, j ≠ axis → 5 ≤ width j) {colors : Nat} (color : Point k → Nat)
    (bounded : ∀ p, Inside width p → color p < colors)
    (rule : ∀ c, c < colors → Dual width (fun p => color p = c)) :
    Horizontal (width axis) colors (fun x y => color (stripPoint axis x y)) := by
  constructor
  · intro x y xx yy
    exact bounded _ (stripInside yy (fun j hj => Nat.lt_of_lt_of_le xx (wide j hj)))
  · intro i d a b c low high small aa bb cc close same
    have x1 : Inside width (stripPoint axis i a) :=
      stripInside aa (fun j hj => by have h := wide j hj; omega)
    have x2 : Inside width (stripPoint axis (i+d) b) :=
      stripInside bb (fun j hj => Nat.lt_of_lt_of_le small (wide j hj))
    obtain ⟨d', route, ht, walks, avoid⟩ := rule c cc _ _ x1 x2 same
    have length := unique_tight ht (strip_tight (exists_other dimension axis) close)
    subst d'
    exact axis_walk color walks avoid (by omega)

theorem dual_at_least_three {width : Point k} (axis : Fin k) (dimension : 2 ≤ k)
    (thin : width axis = 3) (wide : ∀ j, j ≠ axis → 5 ≤ width j)
    (color : Point k → Nat) (bounded : ∀ p, Inside width p → color p < 2)
    (rule : ∀ c, c < 2 → Dual width (fun p => color p = c)) : False := by
  have h := strip_horizontal axis dimension wide color bounded rule
  rw [thin] at h
  exact horizontal_no_width3_two _ h

theorem dual_at_least_four {width : Point k} (axis : Fin k) (dimension : 2 ≤ k)
    (thin : width axis = 4) (wide : ∀ j, j ≠ axis → 5 ≤ width j)
    (color : Point k → Nat) (bounded : ∀ p, Inside width p → color p < 3)
    (rule : ∀ c, c < 3 → Dual width (fun p => color p = c)) : False := by
  have h := strip_horizontal axis dimension wide color bounded rule
  rw [thin] at h
  exact horizontal_no_width4_three _ h

theorem no_two_colors_in_width_three {width : Point k} (axis : Fin k) (dimension : 2 ≤ k)
    (thin : width axis = 3) (wide : ∀ j, j ≠ axis → 5 ≤ width j) :
    ¬ Colorable width (Dual width) 2 := by
  rintro ⟨paint,valid⟩
  apply dual_at_least_three axis dimension thin wide (fun p => (paint p).val)
    (fun p _ => (paint p).isLt)
  intro c hc
  have eq : (fun p => (paint p).val = c) = (fun p => paint p = (⟨c,hc⟩ : Fin 2)) := by
    funext p
    exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [eq]
  exact valid ⟨c,hc⟩

theorem no_three_colors_in_width_four {width : Point k} (axis : Fin k) (dimension : 2 ≤ k)
    (thin : width axis = 4) (wide : ∀ j, j ≠ axis → 5 ≤ width j) :
    ¬ Colorable width (Dual width) 3 := by
  rintro ⟨paint,valid⟩
  apply dual_at_least_four axis dimension thin wide (fun p => (paint p).val)
    (fun p _ => (paint p).isLt)
  intro c hc
  have eq : (fun p => (paint p).val = c) = (fun p => paint p = (⟨c,hc⟩ : Fin 3)) := by
    funext p
    exact propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [eq]
  exact valid ⟨c,hc⟩

end StrongGrid

#print axioms StrongGrid.dual_at_least_three
#print axioms StrongGrid.dual_at_least_four
#print axioms StrongGrid.no_two_colors_in_width_three
#print axioms StrongGrid.no_three_colors_in_width_four
