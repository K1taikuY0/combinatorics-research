import Std

namespace Blowup

variable {V C : Type} [DecidableEq V]

def NoFour (edge : V → V → C) : Prop :=
  ∀ (f : Fin 4 → V) (c : C), (∀ i j, i ≠ j → f i ≠ f j) →
    (∀ i j, i ≠ j → edge (f i) (f j) = c) → False

def paint (base : V → C) (edge : V → V → C) (p q : V × Fin 3) :=
  if p.1 = q.1 then base p.1 else edge p.1 q.1

/-- A third copy is allowed only at a vertex having no incident edge
of its own colour. -/
def Allowed (base : V → C) (edge : V → V → C) (p : V × Fin 3) : Prop :=
  p.2.val < 2 ∨ ∀ v, p.1 ≠ v → edge p.1 v ≠ base p.1

private theorem complement : ∀ i j : Fin 4, i ≠ j →
    ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  intro i j diff
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    first | contradiction | exact ⟨0,1,by decide⟩ | exact ⟨0,2,by decide⟩ |
      exact ⟨0,3,by decide⟩ | exact ⟨1,2,by decide⟩ | exact ⟨1,3,by decide⟩ |
      exact ⟨2,3,by decide⟩

private theorem no_four_ranks : ∀ a b c d : Fin 3,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False := by
  intros
  omega

theorem preserves (base : V → C) (edge : V → V → C)
    (valid : NoFour edge)
    (quota : ∀ u v w, u ≠ v → u ≠ w → edge u v = base u → edge u w = base u → v = w)
    (ends : ∀ u v, u ≠ v → edge u v = base u → base v ≠ base u)
    (f : Fin 4 → V × Fin 3) (c : C)
    (allow : ∀ i, Allowed base edge (f i))
    (inj : ∀ i j, i ≠ j → f i ≠ f j)
    (mono : ∀ i j, i ≠ j → paint base edge (f i) (f j) = c) : False := by
  have cross (i j : Fin 4) (ij : i ≠ j) (h : (f i).1 ≠ (f j).1) :
      edge (f i).1 (f j).1 = c := by simpa [paint,h] using mono i j ij
  have internal (i j : Fin 4) (ij : i ≠ j) (h : (f i).1 = (f j).1) :
      base (f i).1 = c := by simpa only [paint,if_pos h] using mono i j ij
  have ranks (i j : Fin 4) (ij : i ≠ j) (h : (f i).1 = (f j).1) :
      (f i).2 ≠ (f j).2 := fun e => inj i j ij (Prod.ext h e)
  by_cases collision : ∃ i j, i ≠ j ∧ (f i).1 = (f j).1
  · obtain ⟨i,j,ij,h⟩ := collision
    obtain ⟨k,l,ik,il,jk,jl,kl⟩ := complement i j ij
    have bc := internal i j ij h
    have third {r s : Fin 4} (ir : i ≠ r) (jr : j ≠ r)
        (ir' : (f i).1 = (f r).1) (is' : (f i).1 ≠ (f s).1) : False := by
      have two (a : Fin 4) (eq : (f a).1 = (f i).1) : (f a).2.val < 2 := by
        have ne : (f a).1 ≠ (f s).1 := eq ▸ is'
        have diff : a ≠ s := fun e => ne (congrArg (fun v => (f v).1) e)
        exact (allow a).resolve_right (fun hat =>
          hat _ ne ((cross a s diff ne).trans ((congrArg base eq).trans bc).symm))
      have a := two i rfl
      have b := two j h.symm
      have d := two r ir'.symm
      have ab := ranks i j ij h
      have ad := ranks i r ir ir'
      have bd := ranks j r jr (h.symm.trans ir')
      omega
    by_cases x : (f i).1 = (f k).1
    · by_cases y : (f i).1 = (f l).1
      · exact no_four_ranks _ _ _ _ (ranks i j ij h) (ranks i k ik x)
          (ranks i l il y) (ranks j k jk (h.symm.trans x))
          (ranks j l jl (h.symm.trans y)) (ranks k l kl (x.symm.trans y))
      · exact third ik jk x y
    · by_cases y : (f i).1 = (f l).1
      · exact third il jl y x
      · have ec := (cross i k ik x).trans bc.symm
        have same := quota _ _ _ x y ec ((cross i l il y).trans bc.symm)
        exact ends _ _ x ec ((internal k l kl same).trans bc.symm)
  · have projected : ∀ i j, i ≠ j → (f i).1 ≠ (f j).1 :=
      fun i j ij e => collision ⟨i,j,ij,e⟩
    exact valid (fun i => (f i).1) c projected (fun i j ij => cross i j ij (projected i j ij))

end Blowup
