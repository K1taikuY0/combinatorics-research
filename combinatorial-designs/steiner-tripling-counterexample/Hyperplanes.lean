import Cubic

namespace SteinerCubic

def asCoordinates (x : Vector) : List F₃ := [x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2.1, x.2.2.2]

def fromCoordinates (x : Nat → F₃) : Vector := ((x 0,x 1,x 2),(x 3,x 4,x 5))

def get (a : Vector) (i : Nat) : F₃ := (asCoordinates a)[i]?.getD 0

def kernelBasis (a : Vector) : List Vector :=
  let pivot := (List.range 6).find? (fun i => get a i != 0) |>.getD 0
  ((List.range 6).filter (· != pivot)).map fun i =>
    fromCoordinates (fun j => if j = i then 1 else if j = pivot then 0 - get a i * get a pivot else 0)

def goodTriple (a x y z : Vector) : Bool :=
  (dot a x == 0) && (dot a y == 0) && (dot a z == 0) && (volume x y z != 0)

def checkKernel (a : Vector) : Bool :=
  (kernelBasis a).any fun x => (kernelBasis a).any fun y => (kernelBasis a).any fun z => goodTriple a x y z

theorem check_every_kernel : ∀ a : Vector, a ≠ vzero → checkKernel a = true := by
  have productCases : ∀ a b c d e f : F₃,
      ((a,b,c),(d,e,f)) ≠ vzero → checkKernel ((a,b,c),(d,e,f)) = true := by
    native_decide
  rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  exact productCases a b c d e f

theorem no_isotropic_hyperplane {a : Vector} (notZero : a ≠ vzero) :
    ∃ x y z : Vector, dot a x = 0 ∧ dot a y = 0 ∧ dot a z = 0 ∧ volume x y z ≠ 0 := by
  have passed := check_every_kernel a notZero
  simp only [checkKernel, List.any_eq_true] at passed
  obtain ⟨x, _, y, _, z, _, w⟩ := passed
  simp only [goodTriple, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at w
  exact ⟨x,y,z,w.1.1.1,w.1.1.2,w.1.2,w.2⟩

def basisPoint (i : Nat) : Vector := fromCoordinates (fun j => if j = i then 1 else 0)

theorem volume_nonzero : volume (basisPoint 0) (basisPoint 1) (basisPoint 2) ≠ 0 := by native_decide

end SteinerCubic

#print axioms SteinerCubic.no_isotropic_hyperplane
