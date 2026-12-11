import CupObstruction
import CupReplay

namespace BinaryCases

open CupObstruction

def heapDistance₀ (v w : Nat) : Nat := CupReplay.treeDistance (v + 1) (w + 1)

def leaf₂ (v : Nat) : Bool := decide (3 ≤ v ∧ v < 7)

theorem height_two_root_impossible {s : State}
    (play : Play heapDistance₀ 7 leaf₂ leaf₂ s) :
    ¬ (∀ i, i < 7 → i ≠ 0 → s i = ⟨0, 0, 0⟩) := by
  intro empty
  have indep : ∀ x y, leaf₂ x = true → leaf₂ y = true → x ≠ y → heapDistance₀ x y ≠ 1 := by
    have checked : ∀ x y : Fin 7, leaf₂ x.val = true → leaf₂ y.val = true →
        x.val ≠ y.val → heapDistance₀ x.val y.val ≠ 1 := by native_decide
    intro x y hx hy different
    have xb : x < 7 := by simpa [leaf₂] using (of_decide_eq_true hx).2
    have yb : y < 7 := by simpa [leaf₂] using (of_decide_eq_true hy).2
    exact checked ⟨x, xb⟩ ⟨y, yb⟩ hx hy different
  have farRule : ∀ x, leaf₂ x = true → heapDistance₀ x 0 ≠ 1 := by
    have checked : ∀ x : Fin 7, leaf₂ x.val = true → heapDistance₀ x.val 0 ≠ 1 := by native_decide
    intro x hx
    have xb : x < 7 := by simpa [leaf₂] using (of_decide_eq_true hx).2
    exact checked ⟨x, xb⟩ hx
  have bound : ∀ x, x < 7 → heapDistance₀ x 0 ≤ 2 := by
    have checked : ∀ x : Fin 7, heapDistance₀ x.val 0 ≤ 2 := by native_decide
    exact fun x h => checked ⟨x, h⟩
  have counting := independent_obstruction (r := 0) (D := 2) (by decide)
    (show leaf₂ 0 = false by decide) indep farRule bound play empty
  change 4 ≤ 2 at counting
  omega

end BinaryCases

#print axioms BinaryCases.height_two_root_impossible
