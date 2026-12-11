import Std

/-! The b=1 multitransfer game. The first coordinate decreases on all
nonvertical moves. A simultaneous construction of the two parities
accounts for the unlimited subtraction of one from the second heap. -/

namespace TransferOne

def IsMex (options : Nat → Prop) (v : Nat) : Prop :=
  ¬ options v ∧ ∀ k, k < v → options k

theorem mex_unique {options : Nat → Prop} {u v : Nat}
    (hu : IsMex options u) (hv : IsMex options v) : u = v := by
  rcases Nat.lt_trichotomy u v with less | equal | greater
  · exact False.elim (hu.1 (hv.2 u less))
  · exact equal
  · exact False.elim (hv.1 (hu.2 v greater))

def parityFlip (n : Nat) : Nat := if n % 2 = 0 then n + 1 else n - 1

theorem flip_involution (n : Nat) : parityFlip (parityFlip n) = n := by
  unfold parityFlip
  split <;> split <;> omega

private theorem flip_neq (n : Nat) : parityFlip n ≠ n := by
  unfold parityFlip
  split <;> omega

theorem mex_insert_flip {options : Nat → Prop} {v : Nat} (h : IsMex options v) :
    IsMex (fun k => (∃ t, options t ∧ parityFlip t = k) ∨ k = v) (parityFlip v) := by
  constructor
  · rintro (⟨t,ht,eq⟩ | same)
    · have equals := congrArg parityFlip eq
      rw [flip_involution, flip_involution] at equals
      exact h.1 (equals ▸ ht)
    · exact flip_neq _ same
  · intro k smaller
    by_cases equal : k = v
    · exact Or.inr equal
    · refine Or.inl ⟨parityFlip k, ?_, flip_involution k⟩
      apply h.2
      unfold parityFlip at smaller ⊢
      split at smaller <;> split <;> omega

/-- The mex recurrence for the transfer-only game with b=1, rewritten
using the diagonal index. The old entries are independent of y after
the parity shift. -/
def TransferMoves (c x : Nat) (g : Nat → Nat) (v : Nat) : Prop :=
  ∃ j, 1 ≤ j ∧ j ≤ c ∧ j ≤ x ∧ g (x-j) = v

theorem interval_mod_mex (c x : Nat) :
    IsMex (TransferMoves c x (fun k => k % (c+1))) (x % (c+1)) := by
  constructor
  · rintro ⟨j,hj,hjc,hjx,eq⟩
    change (x - j) % (c+1) = x % (c+1) at eq
    have splitX : (x - j) + j = x := by omega
    have same : ((x - j) + j) % (c+1) = x % (c+1) := congrArg (· % (c+1)) splitX
    rw [Nat.add_mod, eq, Nat.mod_eq_of_lt (by omega : j < c+1)] at same
    have rangeX := Nat.mod_lt x (by omega : 0 < c + 1)
    by_cases below : x % (c+1) + j < c+1
    · rw [Nat.mod_eq_of_lt below] at same
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : c+1 ≤ x % (c+1) + j),
        Nat.mod_eq_of_lt (by omega : x % (c+1) + j - (c+1) < c+1)] at same
      omega
  · intro v lower
    let r := x % (c+1)
    let d := r - v
    have less := Nat.mod_lt x (by omega : 0 < c+1)
    have leX := Nat.mod_le x (c+1)
    have range : 1 ≤ d ∧ d ≤ c ∧ d ≤ x := by
      dsimp [d,r] at *
      omega
    refine ⟨d,range.1,range.2.1,range.2.2,?_⟩
    have splitX : x = (c+1) * (x/(c+1)) + r := by
      have q := Nat.mod_add_div x (c+1)
      dsimp [r]
      omega
    have splitD : x - d = v + (c+1) * (x/(c+1)) := by
      have dSplit : d + v = r := by dsimp [d,r]; omega
      omega
    change (x-d) % (c+1) = v
    rw [splitD, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by dsimp [r] at *; omega)

def shiftParity (x : Nat) (v : Nat) : Nat := if x % 2 = 0 then v else parityFlip v

def Values (c x y : Nat) : Nat := shiftParity (x+y) (x % (c+1))

theorem values_vertical (c x y : Nat) : Values c x (y+1) = parityFlip (Values c x y) := by
  unfold Values shiftParity
  split <;> split <;> first | exact (flip_involution _).symm | rfl | omega

def Landing (a c x y : Nat) (g : Nat → Nat → Nat) (v : Nat) : Prop :=
  (0 < y ∧ g x (y-1) = v) ∨
  (a ≤ x ∧ g (x-a) y = v) ∨
  ∃ j, 1 ≤ j ∧ j ≤ c ∧ j ≤ x ∧ g (x-j) (y+j) = v

private theorem landing_parity (x y j : Nat) (bound : j ≤ x) :
    x - j + (y+j) = x+y := by omega

/-- A positive even horizontal step at most c does not lead to
the value assigned to the current position. -/
theorem horizontal_redundant {a c x y : Nat} (positive : 0 < a) (le : a ≤ c)
    (evenA : a % 2 = 0) (ax : a ≤ x) : Values c (x-a) y ≠ Values c x y := by
  have sameParity : (x-a+y)%2 = (x+y)%2 := by omega
  unfold Values shiftParity
  rw [sameParity]
  have unequal : (x-a) % (c+1) ≠ x % (c+1) := by
    exact fun eq => (interval_mod_mex c x).1 ⟨a,positive,le,ax,eq⟩
  split
  · exact unequal
  · intro equal
    have inv := congrArg parityFlip equal
    rw [flip_involution, flip_involution] at inv
    exact unequal inv

private theorem shifted_options {c x y k : Nat} :
    (∃ j, 1 ≤ j ∧ j ≤ c ∧ j ≤ x ∧ Values c (x-j) (y+j) = k) ↔
    ∃ t, TransferMoves c x (fun w => w % (c+1)) t ∧ shiftParity (x+y) t = k := by
  constructor
  · rintro ⟨j,hj₁,hjc,hjx,eq⟩
    refine ⟨(x-j) % (c+1), ⟨j,hj₁,hjc,hjx,rfl⟩, ?_⟩
    simpa [Values, landing_parity x y j hjx] using eq
  · rintro ⟨_,⟨j,hj₁,hjc,hjx,rfl⟩,eq⟩
    exact ⟨j,hj₁,hjc,hjx, by simpa [Values, landing_parity x y j hjx] using eq⟩

private theorem zero_row_mex {c x : Nat} (odd : c % 2 = 1) :
    IsMex (fun v => ∃ j, 1 ≤ j ∧ j ≤ c ∧ j ≤ x ∧ Values c (x-j) j = v)
      (Values c x 0) := by
  have normal := interval_mod_mex c x
  simp only [Nat.zero_add] at *
  have parity_residue : (x % (c+1)) % 2 = x % 2 := by
    have decomp := Nat.mod_add_div x (c+1)
    have q : ((c+1) * (x/(c+1))) % 2 = 0 := by
      rw [Nat.mul_mod]
      have even : (c+1) % 2 = 0 := by omega
      simp [even]
    omega
  have bounds (j : Nat) (hj₁ : 1 ≤ j) (hjc : j ≤ c) (hjx : j ≤ x)
      (r : Nat) (eq : Values c (x-j) j = r) : ∃ t,
      TransferMoves c x (fun k => k % (c+1)) t ∧ shiftParity x t = r := by
    have h : (∃ j, 1 ≤ j ∧ j ≤ c ∧ j ≤ x ∧ Values c (x-j) (0+j) = r) := by
      exact ⟨j,hj₁,hjc,hjx,by simpa using eq⟩
    simpa using (shifted_options (c := c) (x := x) (y := 0) (k := r)).mp h
  change IsMex (fun v => ∃ j, 1 ≤ j ∧ j ≤ c ∧ j ≤ x ∧ Values c (x-j) j = v)
    (shiftParity x (x % (c+1)))
  by_cases evenX : x % 2 = 0
  · have equivalence (k : Nat) :
        (∃ j, 1 ≤ j ∧ j ≤ c ∧ j ≤ x ∧ Values c (x-j) j = k) ↔
        TransferMoves c x (fun w => w % (c+1)) k := by
      simpa [shiftParity, evenX] using (shifted_options (c := c) (x := x) (y := 0) (k := k))
    exact ⟨fun bad => normal.1 ((equivalence _).mp (by simpa [shiftParity, evenX] using bad)), fun k lt =>
      (equivalence k).mpr (normal.2 k (by simpa [shiftParity, evenX] using lt))⟩
  · have kOdd : x % (c+1) % 2 ≠ 0 := by omega
    have output : shiftParity x (x % (c+1)) = x % (c+1) - 1 := by
      simp [shiftParity, parityFlip, evenX, kOdd]
    constructor
    · rintro ⟨j,hj₁,hjc,hjx,eq⟩
      obtain ⟨t,ht,same⟩ := bounds j hj₁ hjc hjx _ eq
      have eqt : t = x % (c+1) := by
        have h := congrArg parityFlip (show parityFlip t = parityFlip (x % (c+1))
          from by simpa [shiftParity, evenX] using same)
        simpa only [flip_involution] using h
      exact normal.1 (eqt ▸ ht)
    · intro k lt
      have small : parityFlip k < x % (c+1) := by
        rw [output] at lt
        unfold parityFlip
        split <;> omega
      have option := normal.2 _ small
      have h : ∃ t, TransferMoves c x (fun w => w % (c+1)) t ∧
          shiftParity (x+0) t = k := by
        exact ⟨parityFlip k,option,by simp [shiftParity, evenX, flip_involution]⟩
      simpa using (shifted_options (c := c) (x := x) (y := 0) (k := k)).mpr h

private theorem upper_row_mex {c : Nat} (odd : c % 2 = 1) (x y : Nat) :
    IsMex (fun v => (0 < y ∧ Values c x (y-1) = v) ∨
      ∃ j, 1 ≤ j ∧ j ≤ c ∧ j ≤ x ∧ Values c (x-j) (y+j) = v) (Values c x y) := by
  induction y with
  | zero => simpa using (zero_row_mex (c := c) (x := x) odd)
  | succ y ih =>
    have output := values_vertical c x y
    have step := mex_insert_flip ih
    rw [output]
    have optional (k : Nat) :
        (∃ j, 1 ≤ j ∧ j ≤ c ∧ j ≤ x ∧ Values c (x-j) (y+1+j) = k) ↔
        ∃ t, (∃ j, 1 ≤ j ∧ j ≤ c ∧ j ≤ x ∧ Values c (x-j) (y+j) = t) ∧
           parityFlip t = k := by
      constructor
      · rintro ⟨j,b₁,b₂,b₃,eq⟩
        refine ⟨Values c (x-j) (y+j),⟨j,b₁,b₂,b₃,rfl⟩,?_⟩
        rwa [show y+1+j = (y+j)+1 by omega, values_vertical] at eq
      · rintro ⟨t,⟨j,b₁,b₂,b₃,eq⟩,shift⟩
        refine ⟨j,b₁,b₂,b₃,?_⟩
        rw [show y+1+j = (y+j)+1 by omega, values_vertical, eq, shift]
    have options (v : Nat) :
        ((0 < y+1 ∧ Values c x (y+1-1) = v) ∨
          ∃ j, 1 ≤ j ∧ j ≤ c ∧ j ≤ x ∧ Values c (x-j) (y+1+j) = v) ↔
        ((∃ t, ((0 < y ∧ Values c x (y-1) = t) ∨
          ∃ j, 1 ≤ j ∧ j ≤ c ∧ j ≤ x ∧ Values c (x-j) (y+j) = t) ∧ parityFlip t = v)
          ∨ v = Values c x y) := by
      simp only [Nat.zero_lt_succ, Nat.add_sub_cancel, true_and]
      constructor
      · rintro (vert | moves)
        · exact Or.inr vert.symm
        · obtain ⟨t,hm,hs⟩ := (optional v).mp moves
          exact Or.inl ⟨t, Or.inr hm,hs⟩
      · rintro (⟨t,⟨positive,vert⟩ | trans,eq⟩ | fromVertical)
        · left
          have sameY : y-1+1 = y := by omega
          have old := values_vertical c x (y-1)
          rw [sameY,vert,eq] at old
          exact old
        · exact Or.inr ((optional v).mpr ⟨t,trans,eq⟩)
        · exact Or.inl fromVertical.symm
    exact ⟨fun bad => step.1 ((options _).mp bad), fun k smaller =>
      (options k).mpr (step.2 k smaller)⟩

theorem explicit_values {a c : Nat} (positive : 0 < a) (le : a ≤ c)
    (evenA : a % 2 = 0) (oddC : c % 2 = 1) (x y : Nat) :
    IsMex (Landing a c x y (Values c)) (Values c x y) := by
  have base := upper_row_mex oddC x y
  constructor
  · rintro (v | h | t)
    · exact base.1 (Or.inl v)
    · exact horizontal_redundant positive le evenA h.1 h.2
    · exact base.1 (Or.inr t)
  · intro k smaller
    rcases base.2 k smaller with v | t
    · exact Or.inl v
    · exact Or.inr (Or.inr t)

def Solves (a c : Nat) (g : Nat → Nat → Nat) : Prop :=
  ∀ x y, IsMex (Landing a c x y g) (g x y)

theorem solution_unique {a c : Nat} (positive : 0 < a) {g h : Nat → Nat → Nat}
    (hg : Solves a c g) (hh : Solves a c h) : g = h := by
  funext x y
  induction x using Nat.strongRecOn generalizing y with
  | ind x lowerX =>
    induction y using Nat.strongRecOn with
    | ind y lowerY =>
      apply mex_unique (hg x y)
      have options : Landing a c x y g = Landing a c x y h := by
        funext v
        apply propext
        unfold Landing
        constructor <;> rintro (⟨hy,eq⟩ | ⟨ha,eq⟩ | ⟨j,hj,hc,hx,eq⟩)
        · exact Or.inl ⟨hy, (lowerY _ (by omega)).symm.trans eq⟩
        · exact Or.inr (Or.inl ⟨ha, (lowerX _ (by omega) _).symm.trans eq⟩)
        · exact Or.inr (Or.inr ⟨j,hj,hc,hx, (lowerX _ (by omega) _).symm.trans eq⟩)
        · exact Or.inl ⟨hy, (lowerY _ (by omega)).trans eq⟩
        · exact Or.inr (Or.inl ⟨ha, (lowerX _ (by omega) _).trans eq⟩)
        · exact Or.inr (Or.inr ⟨j,hj,hc,hx, (lowerX _ (by omega) _).trans eq⟩)
      rw [options]
      exact hh x y

theorem ground_formula {a c : Nat} (positive : 0 < a) (le : a ≤ c)
    (evenA : a % 2 = 0) (oddC : c % 2 = 1) :
    Solves a c (Values c) ∧ ∀ g, Solves a c g → g = Values c :=
  ⟨explicit_values positive le evenA oddC, fun _ hg =>
    solution_unique positive hg (explicit_values positive le evenA oddC)⟩

def EventuallyHorizontalPeriod (g : Nat → Nat → Nat) (p : Nat) : Prop :=
  0 < p ∧ ∃ start : Nat, ∀ x y, start ≤ x → g (x+p) y = g x y

theorem least_horizontal_period {c : Nat} (odd : c % 2 = 1) (horizon : 2 ≤ c) :
    (∀ x y, Values c (x+(c+1)) y = Values c x y) ∧
    ∀ p, EventuallyHorizontalPeriod (Values c) p → c+1 ∣ p := by
  have even : (c+1)%2 = 0 := by omega
  have period : ∀ x y, Values c (x+(c+1)) y = Values c x y := by
    intro x y
    have same : (x+(c+1)+y)%2 = (x+y)%2 := by omega
    simp [Values, shiftParity, same]
  refine ⟨period, ?_⟩
  rintro p ⟨_, start, eventual⟩
  have repeatedPeriod (x y n : Nat) : Values c (x+n*(c+1)) y = Values c x y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, period, ih]
  have full (x y : Nat) : Values c (x+p) y = Values c x y := by
    have big : start ≤ x+start*(c+1) := by
      have h := Nat.mul_le_mul_left start (by omega : 1 ≤ c+1)
      simp at h
      omega
    have h := eventual _ y big
    have order : x+start*(c+1)+p = x+p+start*(c+1) := by omega
    rw [order, repeatedPeriod, repeatedPeriod] at h
    exact h
  have first := full 0 0
  simp [Values, shiftParity] at first
  by_cases pEven : p%2 = 0
  · exact Nat.dvd_of_mod_eq_zero (by simpa [pEven] using first)
  ·
    have parity_residue : p % (c+1) % 2 = p%2 := by
      have d := Nat.mod_add_div p (c+1)
      have zero : ((c+1)*(p/(c+1))) % 2 = 0 := by rw [Nat.mul_mod, even]; simp
      omega
    have res : p % (c+1) = 1 := by
      simp [pEven, parityFlip, parity_residue] at first
      omega
    have actual : (1+p) % (c+1) = 2 := by
      rw [Nat.add_mod, res, Nat.mod_eq_of_lt (by omega : 1 < c+1)]
      exact Nat.mod_eq_of_lt (by omega)
    have contradictionValue := full 1 0
    have evenSum : (1+p)%2 = 0 := by omega
    simp [Values, shiftParity, parityFlip, actual, evenSum,
      Nat.mod_eq_of_lt (by omega : 1 < c+1)] at contradictionValue

#print axioms ground_formula
#print axioms least_horizontal_period

end TransferOne
