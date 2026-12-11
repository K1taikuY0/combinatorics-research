import Std

/-! A counting obstruction to stacking on a discrete distance space. Marked
vertices must be independent, and the distant ones are counted separately. -/

namespace CupObstruction

structure Pile where
  marked : Nat
  plain : Nat
  distant : Nat

def Pile.size (p : Pile) : Nat := p.marked + p.plain

def Pile.merge (p q : Pile) : Pile :=
  ⟨p.marked + q.marked, p.plain + q.plain, p.distant + q.distant⟩

abbrev State := Nat → Pile

def put (f : Nat → α) (x : Nat) (v : α) (i : Nat) : α := if i = x then v else f i

def initial (mark far : Nat → Bool) : State := fun i =>
  if mark i then ⟨1, 0, if far i then 1 else 0⟩ else ⟨0, 1, 0⟩

def move (s : State) (x y : Nat) : State := put (put s x ⟨0, 0, 0⟩) y ((s x).merge (s y))

def Legal (dist : Nat → Nat → Nat) (n : Nat) (s : State) (x y : Nat) : Prop :=
  x < n ∧ y < n ∧ x ≠ y ∧ 0 < (s x).size ∧ 0 < (s y).size ∧ dist x y = (s x).size

inductive Play (dist : Nat → Nat → Nat) (n : Nat) (mark far : Nat → Bool) : State → Prop
  | start : Play dist n mark far (initial mark far)
  | step {s x y} : Play dist n mark far s → Legal dist n s x y → Play dist n mark far (move s x y)

def mass : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => mass n f + f n

private theorem mass_congr {f g : Nat → Nat} (h : ∀ i, f i = g i) (n : Nat) :
    mass n f = mass n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mass, ih, h]

private theorem mass_congr_below {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : mass n f = mass n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mass, h n (by omega), ih (fun i hi => h i (by omega))]

private theorem mass_zero (n : Nat) : mass n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [mass, Nat.add_zero] using ih

private theorem mass_put {f : Nat → Nat} {n x v : Nat} (hx : x < n) :
    mass n (put f x v) + f x = mass n f + v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl | lt
    · have same : mass x (put f x v) = mass x f := mass_congr_below (by
        intro i hi
        simp [put, Nat.ne_of_lt hi])
      have atx : put f x v x = v := by simp [put]
      simp only [mass, same, atx]
      omega
    · have ne : n ≠ x := by omega
      have eq := ih lt
      simp only [mass, put, if_neg ne] at *
      omega

private theorem mass_move {n x y : Nat} {s : State} {f : Pile → Nat}
    (hx : x < n) (hy : y < n) (hxy : x ≠ y)
    (h0 : f ⟨0, 0, 0⟩ = 0) (hadd : ∀ p q, f (p.merge q) = f p + f q) :
    mass n (fun i => f (move s x y i)) = mass n (fun i => f (s i)) := by
  let base := fun i => f (s i)
  have hform : ∀ i, f (move s x y i) = put (put base x 0) y (base x + base y) i := by
    intro i
    by_cases iy : i = y
    · simp [move, put, iy, base, hadd]
    · by_cases ix : i = x <;> simp [move, put, iy, ix, base, h0, hxy]
  rw [mass_congr hform n]
  change mass n (put (put base x 0) y (base x + base y)) = mass n base
  have first := mass_put (f := base) (v := 0) hx
  have second := mass_put (f := put base x 0) (v := base x + base y) hy
  have atY : put base x 0 y = base y := by simp [put, Ne.symm hxy]
  rw [atY] at second
  omega

private theorem play_mass {dist : Nat → Nat → Nat} {n : Nat} {mark far : Nat → Bool}
    {s : State} (h : Play dist n mark far s) {f : Pile → Nat}
    (h0 : f ⟨0, 0, 0⟩ = 0) (hadd : ∀ p q, f (p.merge q) = f p + f q) :
    mass n (fun i => f (s i)) = mass n (fun i => f (initial mark far i)) := by
  induction h with
  | start => rfl
  | step _ legal ih =>
    rcases legal with ⟨hx, hy, hxy, _, _, _⟩
    exact (mass_move hx hy hxy h0 hadd).trans ih

def PureInvariant (mark far : Nat → Bool) (s : State) : Prop :=
  ∀ i, (s i).plain = 0 → 0 < (s i).marked →
    (s i).marked = 1 ∧ mark i = true ∧ (s i).distant = (if far i then 1 else 0)

private theorem pure_invariant {dist : Nat → Nat → Nat} {n : Nat} {mark far : Nat → Bool}
    (independent : ∀ x y, mark x = true → mark y = true → x ≠ y → dist x y ≠ 1)
    {s : State} (h : Play dist n mark far s) : PureInvariant mark far s := by
  induction h with
  | start =>
    intro i hi hb
    cases hm : mark i <;> simp [initial, hm] at hi hb ⊢
  | @step s x y _ legal ih =>
    rcases legal with ⟨_, _, hxy, sx, sy, d⟩
    intro i gi bi
    by_cases iy : i = y
    · subst i
      have here : move s x y y = (s x).merge (s y) := by simp [move, put]
      simp only [here, Pile.merge] at gi bi ⊢
      simp only [Pile.size] at sx sy d
      have px := ih x (by omega) (by omega)
      have py := ih y (by omega) (by omega)
      exact False.elim (independent x y px.2.1 py.2.1 hxy (by omega))
    · by_cases ix : i = x
      · simp [move, put, iy, ix, hxy] at bi
      · simpa [move, put, iy, ix] using ih i (by simpa [move, put, iy, ix] using gi)
          (by simpa [move, put, iy, ix] using bi)

private theorem distant_le_marked {dist : Nat → Nat → Nat} {n : Nat} {mark far : Nat → Bool}
    {s : State} (h : Play dist n mark far s) : ∀ i, (s i).distant ≤ (s i).marked := by
  induction h with
  | start =>
    intro i
    cases hm : mark i <;> cases hf : far i <;> simp [initial, hm, hf]
  | @step s x y _ legal ih =>
    rcases legal with ⟨_, _, hxy, _, _, _⟩
    intro i
    by_cases iy : i = y
    · subst i
      simpa [move, put, Pile.merge] using Nat.add_le_add (ih x) (ih y)
    · by_cases ix : i = x
      · simp [move, put, iy, ix, hxy]
      · simpa [move, put, iy, ix] using ih i

private theorem target_bound {dist : Nat → Nat → Nat} {n r D : Nat} {mark far : Nat → Bool}
    (root : mark r = false)
    (independent : ∀ x y, mark x = true → mark y = true → x ≠ y → dist x y ≠ 1)
    (farRule : ∀ x, far x = true → dist x r ≠ 1)
    (bound : ∀ x, x < n → dist x r ≤ D)
    {s : State} (h : Play dist n mark far s) :
    (s r).distant ≤ (D - 1) * ((s r).plain - 1) := by
  induction h with
  | start => simp [initial, root]
  | @step s x y prior legal ih =>
    rcases legal with ⟨hx, _, hxy, sx, sy, ds⟩
    by_cases arrive : r = y
    · subst y
      have charge : (s x).distant ≤ (D - 1) * (s x).plain := by
        by_cases zx : (s x).plain = 0
        · have bx : 0 < (s x).marked := by simp only [Pile.size] at sx; omega
          have p := pure_invariant independent prior x zx bx
          have near : far x = false := by
            cases flag : far x
            · rfl
            · exact False.elim (farRule x flag (by simp [ds, Pile.size, zx, p.1]))
          simp [p.2.2, near]
        · have cap := bound x hx
          simp only [ds, Pile.size] at cap
          have inclusion := distant_le_marked prior x
          exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zx))
      have targetPos : 0 < (s r).plain := by
        apply Nat.pos_of_ne_zero
        intro zr
        have br : 0 < (s r).marked := by simp only [Pile.size] at sy; omega
        have marked := (pure_invariant independent prior r zr br).2.1
        simp [root] at marked
      have split : (s x).plain + ((s r).plain - 1) ≤ (s x).plain + (s r).plain - 1 := by omega
      have here : move s x r r = (s x).merge (s r) := by simp [move, put]
      simp only [here, Pile.merge]
      calc
        (s x).distant + (s r).distant ≤
            (D - 1) * (s x).plain + (D - 1) * ((s r).plain - 1) := Nat.add_le_add charge ih
        _ = (D - 1) * ((s x).plain + ((s r).plain - 1)) := (Nat.mul_add ..).symm
        _ ≤ (D - 1) * ((s x).plain + (s r).plain - 1) := Nat.mul_le_mul_left _ split
    · by_cases leave : r = x
      · simp [move, put, arrive, leave, hxy]
      · simpa [move, put, arrive, leave] using ih

private theorem mass_single {s : State} {f : Pile → Nat} {r n : Nat}
    (hr : r < n) (h0 : f ⟨0, 0, 0⟩ = 0) (empty : ∀ i, i < n → i ≠ r → s i = ⟨0, 0, 0⟩) :
    mass n (fun i => f (s i)) = f (s r) := by
  have showPut : ∀ i, i < n → f (s i) = put (fun _ => 0) r (f (s r)) i := by
    intro i hi
    by_cases eq : i = r
    · simp [put, eq]
    · simp [put, eq, empty i hi eq, h0]
  rw [mass_congr_below showPut]
  simpa only [mass_zero, Nat.add_zero, Nat.zero_add] using
    mass_put (f := fun _ => 0) (v := f (s r)) hr

/-- The number of distant marked vertices is at most the eccentricity minus one
times the number of unmarked vertices other than the target. -/
theorem independent_obstruction {dist : Nat → Nat → Nat} {n r D : Nat} {mark far : Nat → Bool}
    (hr : r < n) (root : mark r = false)
    (independent : ∀ x y, mark x = true → mark y = true → x ≠ y → dist x y ≠ 1)
    (farRule : ∀ x, far x = true → dist x r ≠ 1)
    (bound : ∀ x, x < n → dist x r ≤ D)
    {s : State} (h : Play dist n mark far s) (empty : ∀ i, i < n → i ≠ r → s i = ⟨0, 0, 0⟩) :
    mass n (fun i => (initial mark far i).distant) ≤
      (D - 1) * (mass n (fun i => (initial mark far i).plain) - 1) := by
  have a := play_mass h (f := Pile.distant) rfl (fun _ _ => rfl)
  have b := play_mass h (f := Pile.plain) rfl (fun _ _ => rfl)
  rw [← a, ← b, mass_single hr rfl empty, mass_single hr rfl empty]
  exact target_bound root independent farRule bound h

end CupObstruction
