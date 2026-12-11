import Std

namespace SubdividedClique

/-- The two possible middle original vertices in a branch-to-edge geodesic. -/
def MixedGap {V : Type} (branch : V → Bool) (edge : V → V → Bool)
    (colour : Bool) (a u v : V) : Prop :=
  (branch u ≠ colour ∧ edge a u ≠ colour) ∨
  (branch v ≠ colour ∧ edge a v ≠ colour)

/-- The four possible original-vertex pairs inside an edge-to-edge geodesic. -/
def DisjointGap {V : Type} (branch : V → Bool) (edge : V → V → Bool)
    (colour : Bool) (a b u v : V) : Prop :=
  (branch a ≠ colour ∧ branch u ≠ colour ∧ edge a u ≠ colour) ∨
  (branch a ≠ colour ∧ branch v ≠ colour ∧ edge a v ≠ colour) ∨
  (branch b ≠ colour ∧ branch u ≠ colour ∧ edge b u ≠ colour) ∨
  (branch b ≠ colour ∧ branch v ≠ colour ∧ edge b v ≠ colour)

theorem balanced_sizes {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (budget : a * b ≤ a + b) : a = 2 ∧ b = 2 := by
  have both : (a - 2) * 2 + (b - 2) * 2 + 4 ≤ a * b := by
    have decomposition : a = (a - 2) + 2 := by omega
    calc
      (a - 2) * 2 + (b - 2) * 2 + 4 ≤ (a - 2) * b + b * 2 := by
        have monotone := Nat.mul_le_mul_left (a - 2) hb
        omega
      _ = ((a - 2) + 2) * b := by rw [Nat.add_mul, Nat.mul_comm 2 b]
      _ = a * b := by rw [← decomposition]
  exact ⟨by omega, by omega⟩

theorem singleton_conflict {V : Type} {branch : V → Bool} {edge : V → V → Bool}
    {a b s : V} {colour : Bool} (same : branch b = colour)
    (incident : edge a s = colour) :
    ¬ MixedGap branch edge colour a b s := by
  simp [MixedGap, same, incident]

private theorem crossing_match (ac ad bc bd : Bool) :
    (¬ (ac = true ∧ ad = true)) →
    (¬ (bc = true ∧ bd = true)) →
    (¬ (ac = false ∧ bc = false)) →
    (¬ (ad = false ∧ bd = false)) →
    (ac = true ∧ bd = true) ∨ (ad = true ∧ bc = true) := by
  cases ac <;> cases ad <;> cases bc <;> cases bd <;> decide

/-- With a balanced two-by-two split, the crossing edges force a bad red pair. -/
theorem four_branch_obstruction {V : Type} {branch : V → Bool}
    {edge : V → V → Bool} {a b c d : V}
    (redA : branch a = true) (redB : branch b = true)
    (redCD : edge c d = true) (redDC : edge d c = true)
    (aQuota : ¬ (edge a c = true ∧ edge a d = true))
    (bQuota : ¬ (edge b c = true ∧ edge b d = true))
    (cQuota : ¬ (edge a c = false ∧ edge b c = false))
    (dQuota : ¬ (edge a d = false ∧ edge b d = false))
    (visibleACBD : edge a c = true → edge b d = true → DisjointGap branch edge true a c b d)
    (visibleADBC : edge a d = true → edge b c = true → DisjointGap branch edge true a d b c) :
    False := by
  rcases crossing_match (edge a c) (edge a d) (edge b c) (edge b d)
      aQuota bQuota cQuota dQuota with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simpa [DisjointGap, redA, redB, redCD] using visibleACBD h₁ h₂
  · simpa [DisjointGap, redA, redB, redDC] using visibleADBC h₁ h₂

/-- Numerical part of the two-branch-colour bound after applying R(3,4). -/
theorem two_branch_colours {a b : Nat}
    (bounds : (a ≤ 3 ∧ b ≤ 8) ∨ (a ≤ 8 ∧ b ≤ 3)) :
    a + b ≤ 11 := by omega

/-- Numerical part of the three-branch-colour bound after applying R(3,3). -/
theorem three_branch_colours {a b c : Nat}
    (bounds : (a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2) ∨
      (a ≤ 5 ∧ ((b ≤ 2 ∧ c ≤ 1) ∨ (b ≤ 1 ∧ c ≤ 2)))) :
    a + b + c ≤ 8 := by omega

/-- The six edges of a complete graph on four distinct vertices do not have
one common colour. -/
private abbrev SafeFour {V C : Type} (edge : V → V → C) (a b c d : V) : Prop :=
  a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ (edge a b = edge a c ∧ edge a b = edge a d ∧
       edge a b = edge b c ∧ edge a b = edge b d ∧ edge a b = edge c d)

abbrev NoMonoK4 {V C : Type} (edge : V → V → C) : Prop :=
  ∀ a b c d, SafeFour edge a b c d

abbrev AvoidEndpoints {V C : Type} (branch : V → C) (edge : V → V → C) : Prop :=
  ∀ u v, u ≠ v → edge u v ≠ branch u ∧ edge u v ≠ branch v

/-- An edge avoiding the two endpoint colours must use the third colour. -/
theorem cross_uses_third {x y third paint : Fin 3}
    (xy : x ≠ y) (xt : x ≠ third) (yt : y ≠ third)
    (px : paint ≠ x) (py : paint ≠ y) : paint = third := by
  have hx := x.isLt
  have hy := y.isLt
  have ht := third.isLt
  have hp := paint.isLt
  simp only [← Fin.val_ne_iff] at xy xt yt px py
  apply Fin.ext
  omega

/-- A triangle and a same-colour star to an outside vertex cannot coexist. -/
theorem triangle_against_other_group {V C : Type} {edge : V → V → C}
    (valid : NoMonoK4 edge) {a b c d : V} {colour : C}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (aStar : edge a d = colour) (bStar : edge b d = colour)
    (cStar : edge c d = colour) :
    ¬ (edge a b = colour ∧ edge a c = colour ∧ edge b c = colour) := by
  rintro ⟨iab, iac, ibc⟩
  exact valid a b c d ab ac ad bc bd cd
    ⟨iab.trans iac.symm, iab.trans aStar.symm, iab.trans ibc.symm,
     iab.trans bStar.symm, iab.trans cStar.symm⟩

/-- When the four crossing edges have one colour, at least one of the
two internal edges must use another colour. -/
theorem not_both_internal_cross_colour {V C : Type} {edge : V → V → C}
    (valid : NoMonoK4 edge) {a b c d : V} {colour : C}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (acCross : edge a c = colour) (adCross : edge a d = colour)
    (bcCross : edge b c = colour) (bdCross : edge b d = colour) :
    ¬ (edge a b = colour ∧ edge c d = colour) := by
  rintro ⟨iab, icd⟩
  exact valid a b c d ab ac ad bc bd cd
    ⟨iab.trans acCross.symm, iab.trans adCross.symm, iab.trans bcCross.symm,
     iab.trans bdCross.symm, iab.trans icd.symm⟩

/-- Replace a vertex by three copies whose internal edges use the missing colour. -/
def clonedEdge {V C : Type} [DecidableEq V] (branch : V → C) (edge : V → V → C)
    (u v : V × Fin 3) : C :=
  if u.1 = v.1 then branch u.1 else edge u.1 v.1

theorem cloned_symmetric {V C : Type} [DecidableEq V] {branch : V → C}
    {edge : V → V → C} (symm : ∀ u v, edge u v = edge v u) (u v : V × Fin 3) :
    clonedEdge branch edge u v = clonedEdge branch edge v u := by
  by_cases same : u.1 = v.1
  · simp [clonedEdge, same]
  · simp [clonedEdge, same, Ne.symm same, symm u.1 v.1]

theorem cloned_no_mono_k4 {V C : Type} [DecidableEq V] {branch : V → C}
    {edge : V → V → C} (symm : ∀ u v, edge u v = edge v u)
    (avoids : AvoidEndpoints branch edge) (valid : NoMonoK4 edge) :
    NoMonoK4 (clonedEdge branch edge) := by
  intro a b c d ab ac ad bc bd cd
  rintro ⟨acColour, adColour, bcColour, bdColour, cdColour⟩
  let e := clonedEdge branch edge
  have sameFiber {u v w : V × Fin 3} (same : u.1 = v.1)
      (equal : e u v = e u w) : u.1 = w.1 := by
    by_cases different : u.1 = w.1
    · exact different
    · exact False.elim ((avoids u.1 w.1 different).1
        (by simpa only [e, clonedEdge, if_pos same, if_neg different] using equal.symm))
  by_cases hab : a.1 = b.1
  · have hac := sameFiber hab acColour
    have had := sameFiber hab adColour
    have dec (u v : V × Fin 3) (neq : u ≠ v) (fib : u.1 = v.1) :
        u.2.val ≠ v.2.val :=
      fun eq => neq (Prod.ext fib (Fin.ext eq))
    have hab' := dec a b ab hab
    have hac' := dec a c ac hac
    have had' := dec a d ad had
    have hbc' := dec b c bc (hab.symm.trans hac)
    have hbd' := dec b d bd (hab.symm.trans had)
    have hcd' := dec c d cd (hac.symm.trans had)
    have ha := a.2.isLt
    have hb := b.2.isLt
    have hc := c.2.isLt
    have hd := d.2.isLt
    omega
  have hac : a.1 ≠ c.1 := fun same => hab (sameFiber same acColour.symm)
  have had : a.1 ≠ d.1 := fun same => hab (sameFiber same adColour.symm)
  have baColour : e a b = e b a := cloned_symmetric symm a b
  have caColour : e a b = e c a := acColour.trans (cloned_symmetric symm a c)
  have hbc : b.1 ≠ c.1 :=
    fun same => hab (sameFiber same (bcColour.symm.trans baColour)).symm
  have hbd : b.1 ≠ d.1 :=
    fun same => hab (sameFiber same (bdColour.symm.trans baColour)).symm
  have hcd : c.1 ≠ d.1 :=
    fun same => hac (sameFiber same (cdColour.symm.trans caColour)).symm
  have allColours := And.intro acColour (And.intro adColour
    (And.intro bcColour (And.intro bdColour cdColour)))
  apply valid a.1 b.1 c.1 d.1 hab hac had hbc hbd hcd
  simpa only [clonedEdge, if_neg hab, if_neg hac, if_neg had,
    if_neg hbc, if_neg hbd, if_neg hcd] using allColours

private def missingColour (x y : Fin 3) : Fin 3 :=
  if x ≠ 0 ∧ y ≠ 0 then 0 else if x ≠ 1 ∧ y ≠ 1 then 1 else 2

def branchEight (v : Fin 8) : Fin 3 :=
  if v.val < 5 then 0 else if v.val < 7 then 1 else 2

def edgeEight (u v : Fin 8) : Fin 3 :=
  let a := branchEight u
  let b := branchEight v
  if a ≠ b then missingColour a b
  else if a = 0 then
    let delta := (v.val + 5 - u.val) % 5
    if delta = 1 ∨ delta = 4 then 1 else 2
  else 0

def branchEleven (v : Fin 11) : Fin 3 := if v.val < 3 then 0 else 1

def edgeEleven (u v : Fin 11) : Fin 3 :=
  let a := branchEleven u
  let b := branchEleven v
  if a ≠ b then missingColour a b
  else if a = 0 then 1
  else
    let delta := (v.val + 8 - u.val) % 8
    if delta = 1 ∨ delta = 4 ∨ delta = 7 then 2 else 0

def edgeSeventeen (u v : Fin 17) : Fin 3 :=
  let delta := (v.val + 17 - u.val) % 17
  if delta ∈ ([1, 2, 4, 8, 9, 13, 15, 16] : List Nat) then 1 else 0

private def check {n : Nat} (branch : Fin n → Fin 3) (edge : Fin n → Fin n → Fin 3) : Bool :=
  let vs := List.finRange n
  (vs.all fun u => vs.all fun v => decide
    (edge u v = edge v u ∧ (u ≠ v → edge u v ≠ branch u ∧ edge u v ≠ branch v))) &&
  (vs.all fun a => vs.all fun b => vs.all fun c => vs.all fun d =>
    decide (SafeFour edge a b c d))

private abbrev Verified {n : Nat} (branch : Fin n → Fin 3) (edge : Fin n → Fin n → Fin 3) : Prop :=
  (∀ u v, edge u v = edge v u) ∧ AvoidEndpoints branch edge ∧ NoMonoK4 edge

private theorem mem_fin_range {n : Nat} (v : Fin n) : v ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨v, rfl⟩

private theorem check_correct {n : Nat} {branch : Fin n → Fin 3} {edge : Fin n → Fin n → Fin 3}
    (pass : check branch edge = true) : Verified branch edge := by
  obtain ⟨pair, quad⟩ := Bool.and_eq_true_iff.mp pass
  have correctPair (u v : Fin n) :
      edge u v = edge v u ∧ (u ≠ v → edge u v ≠ branch u ∧ edge u v ≠ branch v) :=
    of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp pair u (mem_fin_range u)) v (mem_fin_range v))
  refine ⟨fun u v => (correctPair u v).1, fun u v => (correctPair u v).2, ?_⟩
  intro a b c d
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp quad a (mem_fin_range a)) b (mem_fin_range b))
      c (mem_fin_range c)) d (mem_fin_range d))

theorem sharpness_certificates :
    Verified branchEight edgeEight ∧ Verified branchEleven edgeEleven ∧
    Verified (fun _ => 2) edgeSeventeen :=
  ⟨check_correct (by native_decide), check_correct (by native_decide),
   check_correct (by native_decide)⟩

end SubdividedClique

#print axioms SubdividedClique.balanced_sizes
#print axioms SubdividedClique.singleton_conflict
#print axioms SubdividedClique.four_branch_obstruction
#print axioms SubdividedClique.two_branch_colours
#print axioms SubdividedClique.three_branch_colours
#print axioms SubdividedClique.cross_uses_third
#print axioms SubdividedClique.triangle_against_other_group
#print axioms SubdividedClique.not_both_internal_cross_colour
#print axioms SubdividedClique.cloned_no_mono_k4
#print axioms SubdividedClique.sharpness_certificates
