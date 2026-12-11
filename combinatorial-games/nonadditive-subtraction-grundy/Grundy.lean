import Std

namespace NonadditiveGrundy

/-- Minimum excluded value among at most three optional values. -/
def mex (a b c : Option Nat) : Nat :=
  if a ≠ some 0 ∧ b ≠ some 0 ∧ c ≠ some 0 then 0
  else if a ≠ some 1 ∧ b ≠ some 1 ∧ c ≠ some 1 then 1
  else if a ≠ some 2 ∧ b ≠ some 2 ∧ c ≠ some 2 then 2
  else 3

theorem mex_spec (a b c : Option Nat) :
    (a ≠ some (mex a b c) ∧ b ≠ some (mex a b c) ∧ c ≠ some (mex a b c)) ∧
      ∀ n < mex a b c, a = some n ∨ b = some n ∨ c = some n := by
  have occurs (n : Nat) (h : ¬ (a ≠ some n ∧ b ≠ some n ∧ c ≠ some n)) :
      a = some n ∨ b = some n ∨ c = some n := by
    by_cases ea : a = some n
    · exact Or.inl ea
    by_cases eb : b = some n
    · exact Or.inr (Or.inl eb)
    by_cases ec : c = some n
    · exact Or.inr (Or.inr ec)
    exact False.elim (h ⟨ea, eb, ec⟩)
  unfold mex
  split
  · simp_all
  rename_i noZero
  have zero := occurs 0 noZero
  split
  · constructor
    · assumption
    · intro n hn
      have : n = 0 := by omega
      subst n
      exact zero
  rename_i noOne
  have one := occurs 1 noOne
  split
  · constructor
    · assumption
    · intro n hn
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · exact zero
      · exact one
  · rename_i noTwo
    have two := occurs 2 noTwo
    constructor
    · constructor
      · intro h
        subst a
        simp at zero one two
        rcases zero with h | h <;> rcases one with i | i <;> rcases two with j | j <;>
          simp_all
      constructor
      · intro h
        subst b
        simp at zero one two
        rcases zero with h | h <;> rcases one with i | i <;> rcases two with j | j <;>
          simp_all
      · intro h
        subst c
        simp at zero one two
        rcases zero with h | h <;> rcases one with i | i <;> rcases two with j | j <;>
          simp_all
    · intro n hn
      have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact zero
      · exact one
      · exact two

def upper (r : Int) : Nat :=
  if r = 1 ∨ r = 5 ∨ r = 8 ∨ r = 9 then 1
  else if r = 2 ∨ r = 6 then 2
  else if r = 4 then 3
  else 0

def lower (r : Int) : Nat :=
  if r = 1 ∨ r = 4 then 1
  else if r = 2 ∨ r = 5 then 2
  else if r = 6 then 3
  else 0

def phase (s : Int) : Nat :=
  if s = -20 ∨ s = 9 then 3
  else if s = -7 ∨ s = -2 then 2
  else if s < 0 then upper (s % 11)
  else lower (s % 7)

private theorem upper_tail {s : Int} (bound : s ≤ -21) :
    phase s = upper (s % 11) := by
  have a : ¬ (s = -20 ∨ s = 9) := by omega
  have b : ¬ (s = -7 ∨ s = -2) := by omega
  have c : s < 0 := by omega
  simp [phase, a, b, c]

private theorem lower_tail {s : Int} (bound : 10 ≤ s) :
    phase s = lower (s % 7) := by
  have a : ¬ (s = -20 ∨ s = 9) := by omega
  have b : ¬ (s = -7 ∨ s = -2) := by omega
  have c : ¬ s < 0 := by omega
  simp [phase, a, b, c]

private theorem upper_recurrence : ∀ r : Fin 11,
    let s : Int := r.val
    upper s = mex (some (upper ((s + 13) % 11))) (some (upper ((s - 16) % 11)))
      (some (upper ((s - 6) % 11))) := by decide

private theorem lower_recurrence : ∀ r : Fin 7,
    let s : Int := r.val
    lower s = mex (some (lower ((s + 13) % 7))) (some (lower ((s - 16) % 7)))
      (some (lower ((s - 6) % 7))) := by decide

private theorem phase_middle : ∀ z : Fin 59,
    let s : Int := (z.val : Int) - 33
    phase s = mex (some (phase (s + 13))) (some (phase (s - 16))) (some (phase (s - 6))) := by
  decide

/-- The recurrence on the integer phase before imposing legality. -/
theorem phase_recurrence (s : Int) :
    phase s = mex (some (phase (s + 13))) (some (phase (s - 16))) (some (phase (s - 6))) := by
  by_cases h₁ : s ≤ -34
  · rw [upper_tail (by omega : s ≤ -21), upper_tail (by omega : s + 13 ≤ -21),
      upper_tail (by omega : s - 16 ≤ -21), upper_tail (by omega : s - 6 ≤ -21)]
    let z : Fin 11 := ⟨(s % 11).toNat, by omega⟩
    have eq : (z.val : Int) = s % 11 := by dsimp [z]; omega
    have a : (s + 13) % 11 = ((s % 11 + 13) % 11) := by omega
    have b : (s - 16) % 11 = ((s % 11 - 16) % 11) := by omega
    have c : (s - 6) % 11 = ((s % 11 - 6) % 11) := by omega
    rw [a, b, c]
    simpa only [eq] using upper_recurrence z
  by_cases h₂ : 26 ≤ s
  · rw [lower_tail (by omega : 10 ≤ s), lower_tail (by omega : 10 ≤ s + 13),
      lower_tail (by omega : 10 ≤ s - 16), lower_tail (by omega : 10 ≤ s - 6)]
    let z : Fin 7 := ⟨(s % 7).toNat, by omega⟩
    have eq : (z.val : Int) = s % 7 := by dsimp [z]; omega
    have a : (s + 13) % 7 = ((s % 7 + 13) % 7) := by omega
    have b : (s - 16) % 7 = ((s % 7 - 16) % 7) := by omega
    have c : (s - 6) % 7 = ((s % 7 - 6) % 7) := by omega
    rw [a, b, c]
    simpa only [eq] using lower_recurrence z
  let z : Fin 59 := ⟨(s + 33).toNat, by omega⟩
  have eq : (z.val : Int) - 33 = s := by dsimp [z]; omega
  simpa only [eq] using phase_middle z

def option (dx dy x y : Nat) (value : Nat) : Option Nat :=
  if dx ≤ x ∧ dy ≤ y then some value else none

def onBoard (x y : Nat) : Nat := phase (42 * (x : Int) - 55 * (y : Int))

def boardOptions (x y : Nat) : Nat :=
  let s : Int := 42 * (x : Int) - 55 * (y : Int)
  mex (option 1 1 x y (phase (s + 13))) (option 3 2 x y (phase (s - 16)))
    (option 8 6 x y (phase (s - 6)))

private theorem corner : ∀ x : Fin 8, ∀ y : Fin 6, onBoard x y = boardOptions x y := by
  decide

private theorem left_band_finite : ∀ x : Fin 8,
    let t : Int := 42 * (x.val : Int)
    upper (t % 11) =
      mex (option 1 1 x 6 (upper ((t + 13) % 11)))
        (option 3 2 x 6 (upper ((t - 16) % 11))) none := by
  decide

private theorem bottom_band_finite : ∀ y : Fin 6,
    let t : Int := -55 * (y.val : Int)
    lower (t % 7) =
      mex (option 1 1 8 y (lower ((t + 13) % 7)))
        (option 3 2 8 y (lower ((t - 16) % 7))) none := by
  decide

theorem board_recurrence (x y : Nat) : onBoard x y = boardOptions x y := by
  let s : Int := 42 * (x : Int) - 55 * (y : Int)
  by_cases hx : 8 ≤ x <;> by_cases hy : 6 ≤ y
  · change phase s = mex (option 1 1 x y (phase (s + 13))) (option 3 2 x y (phase (s - 16)))
      (option 8 6 x y (phase (s - 6)))
    have a : 1 ≤ x ∧ 1 ≤ y := by omega
    have b : 3 ≤ x ∧ 2 ≤ y := by omega
    have c : 8 ≤ x ∧ 6 ≤ y := ⟨hx, hy⟩
    simp only [option, if_pos a, if_pos b, if_pos c]
    exact phase_recurrence s
  · change phase s = mex (option 1 1 x y (phase (s + 13))) (option 3 2 x y (phase (s - 16)))
      (option 8 6 x y (phase (s - 6)))
    have b : 61 ≤ s := by dsimp [s]; omega
    have off₀ : s % 7 = (-55 * (y : Int)) % 7 := by dsimp [s]; omega
    have off₁ : (s + 13) % 7 = (-55 * (y : Int) + 13) % 7 := by dsimp [s]; omega
    have off₂ : (s - 16) % 7 = (-55 * (y : Int) - 16) % 7 := by dsimp [s]; omega
    rw [lower_tail (by omega : 10 ≤ s), lower_tail (by omega : 10 ≤ s + 13),
      lower_tail (by omega : 10 ≤ s - 16), off₀, off₁, off₂]
    have finite := bottom_band_finite ⟨y, by omega⟩
    simp [option, (by omega : 1 ≤ x), (by omega : 3 ≤ x), hx, hy] at finite ⊢
    exact finite
  · change phase s = mex (option 1 1 x y (phase (s + 13))) (option 3 2 x y (phase (s - 16)))
      (option 8 6 x y (phase (s - 6)))
    have b : s ≤ -36 := by dsimp [s]; omega
    have off₀ : s % 11 = (42 * (x : Int)) % 11 := by dsimp [s]; omega
    have off₁ : (s + 13) % 11 = (42 * (x : Int) + 13) % 11 := by dsimp [s]; omega
    have off₂ : (s - 16) % 11 = (42 * (x : Int) - 16) % 11 := by dsimp [s]; omega
    rw [upper_tail (by omega : s ≤ -21), upper_tail (by omega : s + 13 ≤ -21), upper_tail (by omega : s - 16 ≤ -21),
      off₀, off₁, off₂]
    have finite := left_band_finite ⟨x, by omega⟩
    simp [option, (by omega : 1 ≤ y), (by omega : 2 ≤ y), hx, hy] at finite ⊢
    exact finite
  · exact corner ⟨x, by omega⟩ ⟨y, by omega⟩

def scaled (a x y : Nat) : Nat := onBoard (x / a) (y / (2 * a))

private theorem quotient_option {a x y : Nat} (ha : 0 < a) (i j : Nat) :
    option i j (x / a) (y / (2 * a))
      (phase (42 * ((x / a : Nat) - (i : Int)) - 55 * ((y / (2 * a) : Nat) - (j : Int)))) =
    option (a * i) ((2 * a) * j) x y (scaled a (x - a * i) (y - (2 * a) * j)) := by
  have hb : 0 < 2 * a := by omega
  have xok : i ≤ x / a ↔ a * i ≤ x := by
    rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm]
  have yok : j ≤ y / (2 * a) ↔ (2 * a) * j ≤ y := by
    rw [Nat.le_div_iff_mul_le hb, Nat.mul_comm]
  unfold option
  simp only [xok, yok]
  split
  · rename_i legal
    unfold scaled onBoard
    rw [Nat.sub_mul_div x a i legal.1, Nat.sub_mul_div y (2 * a) j legal.2]
    simp only [Int.ofNat_sub (xok.mpr legal.1), Int.ofNat_sub (yok.mpr legal.2)]
  · rfl

theorem scaled_recurrence (a x y : Nat) (ha : 0 < a) :
    scaled a x y =
      mex (option (a * 1) ((2 * a) * 1) x y (scaled a (x - a * 1) (y - (2 * a) * 1)))
        (option (a * 3) ((2 * a) * 2) x y (scaled a (x - a * 3) (y - (2 * a) * 2)))
        (option (a * 8) ((2 * a) * 6) x y (scaled a (x - a * 8) (y - (2 * a) * 6))) := by
  have first := quotient_option (x := x) (y := y) ha 1 1
  have second := quotient_option (x := x) (y := y) ha 3 2
  have third := quotient_option (x := x) (y := y) ha 8 6
  let s : Int := 42 * ↑(x / a) - 55 * ↑(y / (2 * a))
  have step (i j : Nat) (delta : Int) (deltaEq : -42 * (i : Int) + 55 * (j : Int) = delta) :
      42 * (↑(x / a) - (i : Int)) - 55 * (↑(y / (2 * a)) - (j : Int)) = s + delta := by
    dsimp [s]; omega
  have sub (t : Int) : s + (-t) = s - t := by omega
  rw [step 1 1 13 (by decide)] at first
  rw [step 3 2 (-16) (by decide), sub] at second
  rw [step 8 6 (-6) (by decide), sub] at third
  rw [← first, ← second, ← third]
  exact board_recurrence (x / a) (y / (2 * a))

/-- The well-founded Sprague–Grundy recurrence for the scaled subtraction rules. -/
def grundy (a : Nat) (ha : 0 < a) (x y : Nat) : Nat :=
  mex (if h : a * 1 ≤ x ∧ (2 * a) * 1 ≤ y then
          some (grundy a ha (x - a * 1) (y - (2 * a) * 1)) else none)
      (if h : a * 3 ≤ x ∧ (2 * a) * 2 ≤ y then
          some (grundy a ha (x - a * 3) (y - (2 * a) * 2)) else none)
      (if h : a * 8 ≤ x ∧ (2 * a) * 6 ≤ y then
          some (grundy a ha (x - a * 8) (y - (2 * a) * 6)) else none)
termination_by x
decreasing_by all_goals omega

theorem grundy_eq_scaled (a : Nat) (ha : 0 < a) (x y : Nat) :
    grundy a ha x y = scaled a x y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    rw [grundy, scaled_recurrence a x y ha]
    have agree (i j : Nat) (hi : 0 < i) :
        (if a * i ≤ x ∧ (2 * a) * j ≤ y then
          some (grundy a ha (x - a * i) (y - (2 * a) * j)) else none) =
        option (a * i) ((2 * a) * j) x y (scaled a (x - a * i) (y - (2 * a) * j)) := by
      unfold option
      split
      · rename_i legal
        have positive := Nat.mul_pos ha hi
        simp only [if_pos legal, ih _ (by omega : x - a * i < x)]
      · rfl
    simp only [dite_eq_ite, agree 1 1 (by decide), agree 3 2 (by decide), agree 8 6 (by decide)]

theorem grundy_period (a : Nat) (ha : 0 < a) (x y t : Nat) :
    grundy a ha (x + a * (55 * t)) (y + (2 * a) * (42 * t)) =
      grundy a ha x y := by
  rw [grundy_eq_scaled, grundy_eq_scaled]
  unfold scaled onBoard
  rw [Nat.add_mul_div_left _ _ ha, Nat.add_mul_div_left _ _ (by omega : 0 < 2 * a)]
  congr 1
  simp only [Int.natCast_add, Int.natCast_mul, Int.reduceNatCast]
  omega

/-- The zero values recover the previous outcome formula without exceptions. -/
theorem phase_zero_iff (s : Int) :
    phase s = 0 ↔
      (if s < 0 then s % 11 = 0 ∨ s % 11 = 3 ∨ s % 11 = 7 ∨ s % 11 = 10
       else s % 7 = 0 ∨ s % 7 = 3) := by
  unfold phase
  split
  · rename_i h
    rcases h with rfl | rfl <;> decide
  split
  · rename_i h
    rcases h with rfl | rfl <;> decide
  split <;> simp only [upper, lower]
  all_goals (split <;> try omega)
  all_goals (split <;> try omega)
  all_goals (split <;> omega)

#print axioms phase_recurrence
#print axioms mex_spec
#print axioms grundy_eq_scaled
#print axioms grundy_period
#print axioms phase_zero_iff

end NonadditiveGrundy
