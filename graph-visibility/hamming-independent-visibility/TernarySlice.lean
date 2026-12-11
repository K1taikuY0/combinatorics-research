import Std

namespace TernarySlice

set_option maxSynthPendingDepth 128
set_option synthInstance.maxHeartbeats 200000

def distinct (a b c : Fin 3) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

instance (a b c : Fin 3) : Decidable (distinct a b c) := by unfold distinct; infer_instance

def AffineAt (f00 f01 f02 f10 f11 f12 f20 f21 f22 : Fin 3) : Prop :=
    let a := f10 - f00
    let b := f01 - f00
    a ≠ 0 ∧ b ≠ 0 ∧
    f01 = f00 + b ∧ f02 = f00 + b + b ∧
    f10 = f00 + a ∧ f11 = f00 + a + b ∧ f12 = f00 + a + b + b ∧
    f20 = f00 + a + a ∧ f21 = f00 + a + a + b ∧ f22 = f00 + a + a + b + b

instance (f00 f01 f02 f10 f11 f12 f20 f21 f22 : Fin 3) :
    Decidable (AffineAt f00 f01 f02 f10 f11 f12 f20 f21 f22) := by
  unfold AffineAt
  dsimp only
  infer_instance

/-- A proper three-colouring of a two-coordinate slice has the same slope on
all parallel lines. This finite check uses the three symbols as residues. -/
private theorem slopes_checked : ∀ f00 f01 f02 f10 f11 f12 f20 f21 f22 : Fin 3,
    distinct f00 f01 f02 → distinct f10 f11 f12 → distinct f20 f21 f22 →
    distinct f00 f10 f20 → distinct f01 f11 f21 → distinct f02 f12 f22 →
    AffineAt f00 f01 f02 f10 f11 f12 f20 f21 f22 := by
  native_decide

theorem affine_slice (f00 f01 f02 f10 f11 f12 f20 f21 f22 : Fin 3)
    (r0 : distinct f00 f01 f02) (r1 : distinct f10 f11 f12) (r2 : distinct f20 f21 f22)
    (c0 : distinct f00 f10 f20) (c1 : distinct f01 f11 f21) (c2 : distinct f02 f12 f22) :
    ∃ a b : Fin 3, a ≠ 0 ∧ b ≠ 0 ∧
    f01 = f00 + b ∧ f02 = f00 + b + b ∧
    f10 = f00 + a ∧ f11 = f00 + a + b ∧ f12 = f00 + a + b + b ∧
    f20 = f00 + a + a ∧ f21 = f00 + a + a + b ∧ f22 = f00 + a + a + b + b :=
  ⟨f10 - f00, f01 - f00, slopes_checked _ _ _ _ _ _ _ _ _ r0 r1 r2 c0 c1 c2⟩

end TernarySlice

#print axioms TernarySlice.affine_slice
