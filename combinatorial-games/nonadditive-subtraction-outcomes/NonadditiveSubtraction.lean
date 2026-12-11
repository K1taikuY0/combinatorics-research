import Std

namespace NonadditiveSubtraction

/-- An integer phase is losing on one of two residue sets. -/
def phase (s : Int) : Prop :=
  if s < 0 then s % 11 = 0 ∨ s % 11 = 3 ∨ s % 11 = 7 ∨ s % 11 = 10
  else s % 7 = 0 ∨ s % 7 = 3

theorem phase_recurrence (s : Int) :
    phase s ↔ ¬ (phase (s + 13) ∨ phase (s - 16) ∨ phase (s - 6)) := by
  by_cases low : s ≤ -14
  · have h0 : s < 0 := by omega
    have h1 : s + 13 < 0 := by omega
    have h2 : s - 16 < 0 := by omega
    have h3 : s - 6 < 0 := by omega
    simp only [phase, if_pos h0, if_pos h1, if_pos h2, if_pos h3]
    omega
  by_cases high : 16 ≤ s
  · have h0 : ¬ s < 0 := by omega
    have h1 : ¬ s + 13 < 0 := by omega
    have h2 : ¬ s - 16 < 0 := by omega
    have h3 : ¬ s - 6 < 0 := by omega
    simp only [phase, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
    omega
  have h1 : ¬ s + 13 < 0 := by omega
  have h2 : s - 16 < 0 := by omega
  by_cases h0 : s < 0
  · have h3 : s - 6 < 0 := by omega
    simp only [phase, if_pos h0, if_neg h1, if_pos h2, if_pos h3]
    omega
  by_cases h3 : s - 6 < 0
  · simp only [phase, if_neg h0, if_neg h1, if_pos h2, if_pos h3]
    omega
  · simp only [phase, if_neg h0, if_neg h1, if_pos h2, if_neg h3]
    omega

def closed (x y : Int) : Prop := phase (42 * x - 55 * y)

private theorem small_moves_legal {x y a b : Int}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (move : (a = 1 ∧ b = 1) ∨ (a = 3 ∧ b = 2))
    (hit : closed (x - a) (y - b)) : a ≤ x ∧ b ≤ y := by
  rcases move with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [closed, phase] at hit <;> split at hit <;> omega

private theorem large_boundary {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (illegal : ¬ (8 ≤ x ∧ 6 ≤ y)) (hit : closed (x - 8) (y - 6)) :
    (x = 1 ∧ 1 ≤ y) ∨ (3 ≤ x ∧ y = 2) ∨ (x = 3 ∧ 2 ≤ y) := by
  simp only [closed, phase] at hit
  split at hit <;> omega

private theorem alternative {x y : Int}
    (h : (x = 1 ∧ 1 ≤ y) ∨ (3 ≤ x ∧ y = 2) ∨ (x = 3 ∧ 2 ≤ y)) :
    (1 ≤ x ∧ 1 ≤ y ∧ closed (x - 1) (y - 1)) ∨
    (3 ≤ x ∧ 2 ≤ y ∧ closed (x - 3) (y - 2)) := by
  rcases h with ⟨rfl, hy⟩ | ⟨hx, rfl⟩ | ⟨rfl, hy⟩
  · exact Or.inl ⟨by omega, hy, by simp only [closed, phase]; split <;> omega⟩
  · exact Or.inr ⟨hx, by omega, by simp only [closed, phase]; split <;> omega⟩
  · exact Or.inr ⟨by omega, hy, by simp only [closed, phase]; split <;> omega⟩

/-- The two phases model exactly the legal normal-play options. -/
theorem closed_recurrence {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    closed x y ↔ ¬ ((1 ≤ x ∧ 1 ≤ y ∧ closed (x - 1) (y - 1)) ∨
                    (3 ≤ x ∧ 2 ≤ y ∧ closed (x - 3) (y - 2)) ∨
                    (8 ≤ x ∧ 6 ≤ y ∧ closed (x - 8) (y - 6))) := by
  have p1 : 42 * (x - 1) - 55 * (y - 1) = 42 * x - 55 * y + 13 := by omega
  have p2 : 42 * (x - 3) - 55 * (y - 2) = 42 * x - 55 * y - 16 := by omega
  have p3 : 42 * (x - 8) - 55 * (y - 6) = 42 * x - 55 * y - 6 := by omega
  have phase_eq : closed x y ↔ ¬ (closed (x - 1) (y - 1) ∨
                             closed (x - 3) (y - 2) ∨ closed (x - 8) (y - 6)) := by
    simpa only [closed, p1, p2, p3] using phase_recurrence (42 * x - 55 * y)
  rw [phase_eq]
  apply not_congr
  constructor
  · rintro (h1 | h2 | h3)
    · obtain ⟨lx, ly⟩ := small_moves_legal hx hy (Or.inl ⟨rfl, rfl⟩) h1
      exact Or.inl ⟨lx, ly, h1⟩
    · obtain ⟨lx, ly⟩ := small_moves_legal hx hy (Or.inr ⟨rfl, rfl⟩) h2
      exact Or.inr (Or.inl ⟨lx, ly, h2⟩)
    · by_cases legal : 8 ≤ x ∧ 6 ≤ y
      · exact Or.inr (Or.inr ⟨legal.1, legal.2, h3⟩)
      · rcases alternative (large_boundary hx hy legal h3) with ha | hb
        · exact Or.inl ha
        · exact Or.inr (Or.inl hb)
  · rintro (h1 | h2 | h3)
    · exact Or.inl h1.2.2
    · exact Or.inr (Or.inl h2.2.2)
    · exact Or.inr (Or.inr h3.2.2)

/-- Quotient coordinates for the ruleset `(a,2a), (3a,4a), (8a,12a)`. -/
def scaled (a x y : Nat) : Prop := closed (x / a : Nat) (y / (2 * a) : Nat)

private theorem scaled_option {a x y i j : Nat} (ha : 0 < a) :
    (i ≤ x / a ∧ j ≤ y / (2 * a) ∧
      closed ((x / a : Nat) - (i : Int)) ((y / (2 * a) : Nat) - (j : Int))) ↔
    (a * i ≤ x ∧ (2 * a) * j ≤ y ∧ scaled a (x - a * i) (y - (2 * a) * j)) := by
  have h₂ : 0 < 2 * a := by omega
  have can_x : i ≤ x / a ↔ a * i ≤ x := by
    rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm]
  have can_y : j ≤ y / (2 * a) ↔ (2 * a) * j ≤ y := by
    rw [Nat.le_div_iff_mul_le h₂, Nat.mul_comm]
  have step {hx : i ≤ x / a} {hy : j ≤ y / (2 * a)} :
      closed ((x / a : Nat) - (i : Int)) ((y / (2 * a) : Nat) - (j : Int)) ↔
        scaled a (x - a * i) (y - (2 * a) * j) := by
    unfold scaled
    rw [Nat.sub_mul_div x a i (can_x.mp hx), Nat.sub_mul_div y (2 * a) j (can_y.mp hy)]
    simp only [Int.ofNat_sub hx, Int.ofNat_sub hy]
  exact ⟨fun ⟨hx, hy, p⟩ => ⟨can_x.mp hx, can_y.mp hy, (step (hx := hx) (hy := hy)).mp p⟩,
         fun ⟨hx, hy, p⟩ => ⟨can_x.mpr hx, can_y.mpr hy,
           (step (hx := can_x.mpr hx) (hy := can_y.mpr hy)).mpr p⟩⟩

theorem scaled_recurrence (a x y : Nat) (ha : 0 < a) :
    scaled a x y ↔ ¬ (
      (a * 1 ≤ x ∧ (2 * a) * 1 ≤ y ∧ scaled a (x - a * 1) (y - (2 * a) * 1)) ∨
      (a * 3 ≤ x ∧ (2 * a) * 2 ≤ y ∧ scaled a (x - a * 3) (y - (2 * a) * 2)) ∨
      (a * 8 ≤ x ∧ (2 * a) * 6 ≤ y ∧ scaled a (x - a * 8) (y - (2 * a) * 6))) := by
  have reduced := closed_recurrence (x := (x / a : Nat)) (y := (y / (2 * a) : Nat))
      (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
  change scaled a x y ↔ ¬ _ at reduced
  have reduce₁ := scaled_option (x := x) (y := y) (i := 1) (j := 1) ha
  have reduce₂ := scaled_option (x := x) (y := y) (i := 3) (j := 2) ha
  have reduce₃ := scaled_option (x := x) (y := y) (i := 8) (j := 6) ha
  have legal (i q : Nat) : (i : Int) ≤ (q : Int) ↔ i ≤ q := Int.ofNat_le
  rw [← reduce₁, ← reduce₂, ← reduce₃, ← legal, ← legal, ← legal, ← legal, ← legal, ← legal]
  exact reduced

/-- Direct well-founded normal-play outcomes for the scaled three-move ruleset. -/
def previousWin (a : Nat) (ha : 0 < a) (x y : Nat) : Prop :=
  ¬ ((∃ hx : a * 1 ≤ x, ∃ hy : (2 * a) * 1 ≤ y,
            previousWin a ha (x - a * 1) (y - (2 * a) * 1)) ∨
     (∃ hx : a * 3 ≤ x, ∃ hy : (2 * a) * 2 ≤ y,
            previousWin a ha (x - a * 3) (y - (2 * a) * 2)) ∨
     (∃ hx : a * 8 ≤ x, ∃ hy : (2 * a) * 6 ≤ y,
            previousWin a ha (x - a * 8) (y - (2 * a) * 6)))
termination_by x
decreasing_by all_goals omega

/-- Exact outcomes at every position for every positive scale. -/
theorem previousWin_iff_scaled (a : Nat) (ha : 0 < a) (x y : Nat) :
    previousWin a ha x y ↔ scaled a x y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    rw [previousWin, scaled_recurrence a x y ha]
    have option (i j : Nat) (hi : 0 < i) :
        (∃ hx : a * i ≤ x, ∃ hy : (2 * a) * j ≤ y,
              previousWin a ha (x - a * i) (y - (2 * a) * j)) ↔
          (a * i ≤ x ∧ (2 * a) * j ≤ y ∧ scaled a (x - a * i) (y - (2 * a) * j)) := by
      have smaller (hx : a * i ≤ x) : x - a * i < x := by
        have positive := Nat.mul_pos ha hi
        omega
      exact ⟨fun ⟨hx, hy, win⟩ => ⟨hx, hy, (ih _ (smaller hx) _).mp win⟩,
        fun ⟨hx, hy, win⟩ => ⟨hx, hy, (ih _ (smaller hx) _).mpr win⟩⟩
    rw [option 1 1 (by decide), option 3 2 (by decide), option 8 6 (by decide)]

#print axioms phase_recurrence
#print axioms previousWin_iff_scaled

end NonadditiveSubtraction
