import Std

namespace CycleSquareMetric

/-- Lift each edge of a cycle-square walk to a signed step on the integer line. -/
def BoundedSteps (steps : List Int) : Prop :=
  ∀ step ∈ steps, -2 ≤ step ∧ step ≤ 2

theorem displacement_bound {steps : List Int} (legal : BoundedSteps steps) :
    -2 * (steps.length : Int) ≤ steps.sum ∧ steps.sum ≤ 2 * (steps.length : Int) := by
  induction steps with
  | nil => simp
  | cons first rest ih =>
    have head := legal first (by simp)
    have tail := ih (fun x hx => legal x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, Int.natCast_succ]
    omega

private theorem remaining_steps {steps : List Int} {step : Int}
    (legal : BoundedSteps steps) (present : step ∈ steps) :
    steps.sum ≤ step + 2 * ((steps.length : Int) - 1) := by
  induction steps with
  | nil => simp at present
  | cons first rest ih =>
    have head := legal first (by simp)
    have legalRest : BoundedSteps rest := fun x hx => legal x (by simp [hx])
    simp only [List.sum_cons, List.length_cons, Int.natCast_succ]
    rcases List.mem_cons.mp present with rfl | inRest
    · have bound := (displacement_bound legalRest).2
      omega
    · have bound := ih legalRest inRest
      omega

private theorem short_lift {order bound arc total : Int}
    (arcNonnegative : 0 ≤ arc) (backward : bound + arc < order)
    (low : -bound ≤ total) (high : total ≤ bound) (endpoint : total % order = arc) :
    total = arc := by
  by_cases nonnegative : 0 ≤ total
  · rwa [Int.emod_eq_of_lt nonnegative (by omega)] at endpoint
  · have eq := Int.emod_eq_of_lt (by omega : 0 ≤ total + order)
      (by omega : total + order < order)
    have sameMod : (total + order) % order = total % order := by
      rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
    rw [sameMod, endpoint] at eq
    omega

/-- When the forward arc has even length strictly less than half of the
cycle, a walk attaining its lower bound has to use forward steps of size two. -/
theorem forced_even_walk {steps : List Int} {order count : Int}
    (legal : BoundedSteps steps) (nonnegative : 0 ≤ count) (short : 4 * count < order)
    (walkLength : (steps.length : Int) ≤ count)
    (endpoint : steps.sum % order = 2 * count) :
    (steps.length : Int) = count ∧ ∀ step ∈ steps, step = 2 := by
  obtain ⟨lower, upper⟩ := displacement_bound legal
  have total := short_lift (bound := 2 * count) (by omega)
    (by omega) (by omega) (by omega) endpoint
  have exactLength : (steps.length : Int) = count := by omega
  refine ⟨exactLength, ?_⟩
  intro step present
  have bound := remaining_steps legal present
  have two := (legal step present).2
  omega

/-- A walk at most `count` steps long along an arc of length `2*count-1`
has no wraparound lift if even the opposite arc exceeds `2*count`.
Its steps are then positive, allowing at most one unit step. -/
theorem forced_odd_walk {steps : List Int} {order count : Int}
    (legal : BoundedSteps steps) (positive : 0 < count) (short : 4 * count - 1 < order)
    (walkLength : (steps.length : Int) ≤ count)
    (endpoint : steps.sum % order = 2 * count - 1) :
    (steps.length : Int) = count ∧
      steps.sum = 2 * count - 1 ∧ ∀ step ∈ steps, step = 1 ∨ step = 2 := by
  obtain ⟨lower, upper⟩ := displacement_bound legal
  have total := short_lift (bound := 2 * count) (by omega)
    (by omega) (by omega) (by omega) endpoint
  have exactLength : (steps.length : Int) = count := by omega
  refine ⟨exactLength, total, ?_⟩
  intro step present
  have bound := remaining_steps legal present
  have two := (legal step present).2
  omega

/-- Eight consecutive pair sums of the gaps in the two-step circular order
cannot all exceed the unique-forward-walk threshold. -/
theorem eight_gap_obstruction (a b c d e f g h : Nat) :
    let n := a + b + c + d + e + f + g + h
    a + b ≤ n / 4 ∨ b + c ≤ n / 4 ∨ c + d ≤ n / 4 ∨ d + e ≤ n / 4 ∨
      e + f ≤ n / 4 ∨ f + g ≤ n / 4 ∨ g + h ≤ n / 4 ∨ h + a ≤ n / 4 := by
  dsimp
  omega

end CycleSquareMetric

#print axioms CycleSquareMetric.displacement_bound
#print axioms CycleSquareMetric.forced_even_walk
#print axioms CycleSquareMetric.forced_odd_walk
#print axioms CycleSquareMetric.eight_gap_obstruction
