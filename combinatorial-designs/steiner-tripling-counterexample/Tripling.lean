import Hyperplanes
import SteinerFiber

namespace SteinerCubic

open SteinerFiber

theorem ternary_eq (a b : F₃) : ternary a b = 0-a-b := by
  have e : ∀ a b : F₃, ternary a b = 0-a-b := by native_decide
  exact e a b

theorem direction_closed {a x y : Vector} (hx : dot a x = 0) (hy : dot a y = 0) :
    dot a (vnegSum x y) = 0 := by
  rw [dot_negSum, hx, hy]
  decide

theorem dot_zero (a : Vector) : dot a vzero = 0 := by
  have allZero (x : F₃) : x * 0 = 0 := by
    have h : ∀ x : F₃, x * 0 = 0 := by native_decide
    exact h x
  rcases a with ⟨⟨p,q,r⟩,⟨s,t,u⟩⟩
  change (p*0+q*0+r*0)+(s*0+t*0+u*0) = 0
  simp only [allZero]
  decide

def Cover (S : Vector → Prop) (closed : ∀ x y, S x → S y → S (vnegSum x y)) :
    (Subtype S × Layer) → (Subtype S × Layer) → (Subtype S × Layer) := fun x y =>
  (⟨vnegSum x.1.val y.1.val, closed _ _ x.1.property y.1.property⟩,
    (pair (x.1.val,x.2) (y.1.val,y.2)).2)

def quotientOp (S : Vector → Prop) (closed : ∀ x y, S x → S y → S (vnegSum x y)) :
    Subtype S → Subtype S → Subtype S := fun x y =>
  ⟨vnegSum x.val y.val, closed _ _ x.property y.property⟩

theorem quotient_law (S : Vector → Prop) (closed : ∀ x y, S x → S y → S (vnegSum x y)) :
    SteinerLaw (quotientOp S closed) := by
  refine ⟨?_,?_,?_⟩
  · intro p; apply Subtype.ext; exact vnegSum_self p.val
  · intro p q; apply Subtype.ext; exact vnegSum_comm p.val q.val
  · intro p q; apply Subtype.ext; exact vnegSum_inv p.val q.val

theorem cover_lift (S : Vector → Prop) (closed : ∀ x y, S x → S y → S (vnegSum x y)) :
    Lift (quotientOp S closed) (Cover S closed) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro x a b
    have first : (Cover S closed (x,a) (x,b)).1 = x := Subtype.ext (vnegSum_self x.val)
    refine Prod.ext first ?_
    change 0-a-b-twist x.val x.val = ternary a b
    rw [twist_self, ternary_eq]
    have subZero : ∀ c : F₃, c-0 = c := by native_decide
    exact subZero _
  · intro x y b c
    have solve : ∀ b c w : F₃, ∃ a : F₃, 0-a-b-w = c := by
      have h : ∀ b c w : F₃, (0-(0-b-w-c)-b-w) = c := by native_decide
      exact fun b c w => ⟨0-b-w-c,h b c w⟩
    exact solve b c (twist x.val y.val)

theorem pair_law : SteinerLaw pair := ⟨pair_self, pair_comm, pair_inv⟩

private theorem label_shift_rule : ∀ a b c w : F₃,
    0-(a-c)-(b-c)-w = (0-a-b-w)-c := by native_decide

private theorem sub_self_field : ∀ a : F₃, a-a=0 := by native_decide

private theorem section_forces_zero {S : Vector → Prop}
    (closed : ∀ x y, S x → S y → S (vnegSum x y)) (hasZero : S vzero)
    (f : Subtype S → Layer) (sectionRule : Section (Cover S closed) f)
    {x y z : Vector} (hx : S x) (hy : S y) (hz : S z) : volume x y z = 0 := by
  classical
  let constant := f ⟨vzero,hasZero⟩
  let value (x : Vector) : F₃ := if hx : S x then f ⟨x,hx⟩ - constant else 0
  have zeroLabel : value vzero = 0 := by simp [value, hasZero, constant, sub_self_field]
  have preserve : ∀ x y, S x → S y →
      pair (x,value x) (y,value y) = (vnegSum x y,value (vnegSum x y)) := by
    intro a b ha hb
    have h := sectionRule ⟨a,ha⟩ ⟨b,hb⟩
    change 0-f ⟨a,ha⟩-f ⟨b,hb⟩-twist a b = f ⟨vnegSum a b,closed a b ha hb⟩ at h
    refine Prod.ext rfl ?_
    simp only [pair, value, dif_pos ha, dif_pos hb, dif_pos (closed a b ha hb), label_shift_rule]
    rw [h]
  exact section_obstruction hasZero closed value zeroLabel preserve hx hy hz

theorem kernel_no_section {a : Vector} (nz : a ≠ vzero) :
    ¬ ∃ f, Section (Cover (fun x => dot a x = 0) (fun _ _ => direction_closed)) f := by
  rintro ⟨f,h⟩
  obtain ⟨x,y,z,hx,hy,hz,bad⟩ := no_isotropic_hyperplane nz
  exact bad (section_forces_zero _ (dot_zero a) f h hx hy hz)

theorem whole_no_section : ¬ ∃ f, Section (Cover (fun _ => True) (fun _ _ _ _ => trivial)) f := by
  rintro ⟨f,h⟩
  exact volume_nonzero (section_forces_zero _ trivial f h trivial trivial trivial)

theorem kernel_generates {a : Vector} (nz : a ≠ vzero)
    (seeds : List (Subtype (fun x => dot a x = 0) × Layer))
    (full : Spans (quotientOp (fun x => dot a x = 0) (fun _ _ => direction_closed)) (seeds.map Prod.fst)) :
    Spans (Cover (fun x => dot a x = 0) (fun _ _ => direction_closed)) seeds := by
  letI : Nonempty (Subtype (fun x => dot a x = 0)) := ⟨⟨vzero,dot_zero a⟩⟩
  apply (lift_criterion (quotient_law _ _) (cover_lift _ _) seeds full).mpr
  rintro ⟨f,sectionRule,_⟩
  exact kernel_no_section nz ⟨f,sectionRule⟩

def AffineKernel (normal anchor : Vector) (x : Vector) : Prop :=
  ∃ u, dot normal u = 0 ∧ x = vadd anchor u

theorem affine_closed {a b x y : Vector} (hx : AffineKernel a b x) (hy : AffineKernel a b y) :
    AffineKernel a b (vnegSum x y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨vnegSum u v, direction_closed hu hv, vnegSum_translate _ _ _⟩

theorem affine_no_section (normal anchor : Vector) :
    ¬ ∃ f, Section (Cover (AffineKernel normal anchor) (fun _ _ => affine_closed)) f := by
  classical
  rintro ⟨f,h⟩
  let g : Vector → F₃ := fun z => if hz : AffineKernel normal anchor z then f ⟨z,hz⟩ else 0
  apply no_hyperplane_section normal anchor g
  intro x y h₁ h₂
  have atX : AffineKernel normal anchor (vadd anchor x) := ⟨x,h₁,rfl⟩
  have atY : AffineKernel normal anchor (vadd anchor y) := ⟨y,h₂,rfl⟩
  have atZ : AffineKernel normal anchor (vadd anchor (vnegSum x y)) :=
    ⟨vnegSum x y,direction_closed h₁ h₂,rfl⟩
  have rule := h ⟨vadd anchor x, atX⟩ ⟨vadd anchor y, atY⟩
  change (pair (vadd anchor x,f ⟨vadd anchor x,atX⟩) (vadd anchor y,f ⟨vadd anchor y,atY⟩)).2 =
    f ⟨vnegSum (vadd anchor x) (vadd anchor y), affine_closed atX atY⟩ at rule
  have eq : (⟨vnegSum (vadd anchor x) (vadd anchor y), affine_closed atX atY⟩ :
      Subtype (AffineKernel normal anchor)) = ⟨vadd anchor (vnegSum x y), atZ⟩ :=
    Subtype.ext (vnegSum_translate _ _ _)
  rw [eq] at rule
  simp only [g,dif_pos atX,dif_pos atY,dif_pos atZ]
  exact Prod.ext (vnegSum_translate _ _ _) rule

theorem affine_generates (normal anchor : Vector)
    (seeds : List (Subtype (AffineKernel normal anchor) × Layer))
    (full : Spans (quotientOp (AffineKernel normal anchor) (fun _ _ => affine_closed)) (seeds.map Prod.fst)) :
    Spans (Cover (AffineKernel normal anchor) (fun _ _ => affine_closed)) seeds := by
  letI : Nonempty (Subtype (AffineKernel normal anchor)) :=
    ⟨⟨vadd anchor vzero, vzero,dot_zero normal,rfl⟩⟩
  apply (lift_criterion (quotient_law _ _) (cover_lift _ _) seeds full).mpr
  rintro ⟨f,sectionRule,_⟩
  exact affine_no_section normal anchor ⟨f,sectionRule⟩

end SteinerCubic

#print axioms SteinerCubic.cover_lift
#print axioms SteinerCubic.kernel_no_section
#print axioms SteinerCubic.kernel_generates
#print axioms SteinerCubic.affine_generates
