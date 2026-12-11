import Std

namespace CycleSquare

def vertices (n : Nat) : List Nat := List.range n

def separation (n u v : Nat) : Nat :=
  let d := max u v - min u v
  min d (n - d)

def adjacent (n u v : Nat) : Bool := u != v && separation n u v ≤ 2

def distance (n u v : Nat) : Nat := (separation n u v + 1) / 2

def reach (n : Nat) (allowed : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, u, v => u == v
  | k + 1, u, v =>
      u == v ||
        (vertices n).any fun w =>
          adjacent n u w && allowed w && reach n allowed k w v

/-- A walk with the stated length bound. All vertices after the start
must be on the board and satisfy the allowed-vertex test. -/
inductive WalkWithin (n : Nat) (allowed : Nat → Bool) : Nat → Nat → Nat → Prop
  | arrived (k u : Nat) : WalkWithin n allowed k u u
  | advance {k u w v : Nat} : w < n → adjacent n u w = true → allowed w = true →
      WalkWithin n allowed k w v → WalkWithin n allowed (k + 1) u v

theorem reach_iff_walkWithin (n : Nat) (allowed : Nat → Bool) (k u v : Nat) :
    reach n allowed k u v = true ↔ WalkWithin n allowed k u v := by
  induction k generalizing u with
  | zero =>
    constructor
    · intro equal
      have same : u = v := by simpa [reach] using equal
      subst v
      exact .arrived _ _
    · intro walk
      cases walk
      simp [reach]
  | succ k ih =>
    constructor
    · intro checks
      simp only [reach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at checks
      rcases checks with equal | ⟨w, inside, check⟩
      · subst v
        exact .arrived _ _
      · simp only [Bool.and_eq_true] at check
        exact .advance (List.mem_range.mp inside) check.1.1 check.1.2
          ((ih w).mp check.2)
    · intro walk
      cases walk with
      | arrived => simp [reach]
      | advance inside edge permitted remaining =>
        simp only [reach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
        exact Or.inr ⟨_, List.mem_range.mpr inside, ⟨⟨edge, permitted⟩, (ih _).mpr remaining⟩⟩

def visiblePair (n : Nat) (selected : List Nat) (u v : Nat) : Bool :=
  reach n (fun w => w == v || !selected.contains w) (distance n u v) u v

def visible (n : Nat) (selected : List Nat) : Bool :=
  selected.all fun u => selected.all (visiblePair n selected u)

def choose : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, u :: us => (choose k us).map (List.cons u) ++ choose (k + 1) us

/-- Enumerating fixed-size sublists covers every subset in the vertex order. -/
theorem sublist_mem_choose {selected available : List α}
    (sublist : selected.Sublist available) :
    selected ∈ choose selected.length available := by
  induction sublist with
  | slnil => simp [choose]
  | @cons left right a _ ih =>
    cases left with
    | nil => simp [choose]
    | cons b tail => exact List.mem_append.mpr (Or.inr ih)
  | cons₂ a _ ih =>
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, ih, rfl⟩))

def fixedAtZero (n k : Nat) : List (List Nat) :=
  (choose (k - 1) ((vertices n).drop 1)).map (List.cons 0)

def smallMaximum (n : Nat) : Nat :=
  if n ≤ 5 then n else if n ≤ 8 then 5 else 6

def smallExample (n : Nat) : List Nat :=
  if n ≤ 5 then vertices n
  else if n ≤ 7 then [0, 1, 2, 3, 4]
  else if n = 8 then [0, 1, 2, 4, 5]
  else [0, 1, 3, 4, 6, 7]

def connected (n : Nat) (selected : List Nat) : Bool :=
  match selected with
  | [] => false
  | u :: _ => selected.all fun v => reach n selected.contains (selected.length - 1) u v

theorem small_upper : ∀ j : Fin 17,
    let n := j.val + 3
    (fixedAtZero n (smallMaximum n + 1)).all (fun s => !visible n s) = true := by
  native_decide

theorem small_connected_lower : ∀ j : Fin 9,
    let n := j.val + 3
    let s := smallExample n
    s.length = smallMaximum n ∧ visible n s = true ∧ connected n s = true := by
  decide

/-- Difference of the rounding terms across at most three consecutive gaps. -/
theorem balanced_rounding (i r : Nat) :
    ((i + 3) * r) / 7 - (i * r) / 7 ≤ (3 * r + 6) / 7 := by
  have expand : (i + 3) * r = i * r + 3 * r := by
    rw [Nat.add_mul]
  rw [expand]
  omega

/-- The longest three-gap arc is at most half the cycle. -/
theorem balanced_three_gap_bound (q r : Nat) (enough : 3 ≤ q) (remainder : r < 7) :
    2 * (3 * q + 2 * ((3 * r + 6) / 7)) + 1 ≤ 7 * q + 2 * r := by
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The intermediate blocked vertex across two odd gaps misses the even steps. -/
theorem two_gap_blocker {a b : Nat} (aOdd : a % 2 = 1) (bOdd : b % 2 = 1) :
    (a + b) % 2 = 0 ∧ ∀ t, 2 * t ≠ a := by
  refine ⟨by omega, ?_⟩
  intro t equal
  omega

/-- Across three odd gaps, the unique single step can switch parity between
the two internal selected vertices. -/
theorem three_gap_switch {a b c : Nat} (aOdd : a % 2 = 1)
    (bOdd : b % 2 = 1) (cOdd : c % 2 = 1) (bLarge : 3 ≤ b) (cLarge : 3 ≤ c) :
    let s := a + 1
    let length := a + b + c
    s % 2 = 0 ∧ length % 2 = 1 ∧
      a < s ∧ s + 1 < a + b ∧ s + 1 ≤ length ∧
      (∀ t, 2 * t ≠ a) ∧ (∀ t, s + 1 + 2 * t ≠ a + b) := by
  dsimp
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro t equal
    omega
  · intro t equal
    omega

/-- Once the other words are excluded by their obstructed pair,
the four-vertex connected word is exactly 1,2,1. -/
theorem connected_word {a b c : Nat}
    (ha : 1 ≤ a ∧ a ≤ 2) (hb : 1 ≤ b ∧ b ≤ 2) (hc : 1 ≤ c ∧ c ≤ 2)
    (not22l : ¬ (a = 2 ∧ b = 2)) (not22r : ¬ (b = 2 ∧ c = 2))
    (not111 : ¬ (a = 1 ∧ b = 1 ∧ c = 1))
    (not112 : ¬ (a = 1 ∧ b = 1 ∧ c = 2))
    (not211 : ¬ (a = 2 ∧ b = 1 ∧ c = 1))
    (not212 : ¬ (a = 2 ∧ b = 1 ∧ c = 2)) :
    a = 1 ∧ b = 2 ∧ c = 1 := by omega

theorem five_word_conflict {a b c d : Nat}
    (first : a = 1 ∧ b = 2 ∧ c = 1)
    (second : b = 1 ∧ c = 2 ∧ d = 1) : False := by omega

end CycleSquare

#print axioms CycleSquare.sublist_mem_choose
#print axioms CycleSquare.reach_iff_walkWithin
#print axioms CycleSquare.small_upper
#print axioms CycleSquare.small_connected_lower
#print axioms CycleSquare.balanced_rounding
#print axioms CycleSquare.balanced_three_gap_bound
#print axioms CycleSquare.three_gap_switch
#print axioms CycleSquare.connected_word
