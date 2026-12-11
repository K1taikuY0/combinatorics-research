import Std

namespace CupCovers

abbrev Distance := Nat → Nat → Nat

/-- A pile is built by merging two previously built piles. The cost parameter
counts every cup carried by a move, and its support records initial locations. -/
inductive Build (dist : Distance) : List Nat → Nat → Nat → Prop
  | singleton (x : Nat) : Build dist [x] x 0
  | join {xs ys : List Nat} {x y a b : Nat} :
    Build dist xs x a → Build dist ys y b → dist x y = xs.length →
    Build dist (xs ++ ys) y (a + b + xs.length)

theorem Build.positive {dist : Distance} {support : List Nat} {v cost : Nat}
    (h : Build dist support v cost) : 0 < support.length := by
  induction h with
  | singleton => simp
  | join _ _ _ ihA ihB => simp only [List.length_append]; omega

private theorem Build.one {dist : Distance} {support : List Nat} {v cost : Nat}
    (h : Build dist support v cost) (size : support.length = 1) : support = [v] ∧ cost = 0 := by
  cases h with
  | singleton => simp
  | join a b _ =>
    have pa := a.positive
    have pb := b.positive
    simp only [List.length_append] at size
    omega

private theorem Build.two {dist : Distance} {support : List Nat} {v cost : Nat}
    (h : Build dist support v cost) (size : support.length = 2) :
    ∃ u, support = [u, v] ∧ dist u v = 1 ∧ cost = 1 := by
  cases h with
  | singleton => simp at size
  | @join xs ys x y a b hx hy d =>
    have px := hx.positive
    have py := hy.positive
    simp only [List.length_append] at size
    have ox := hx.one (by omega)
    have oy := hy.one (by omega)
    refine ⟨x, ?_, ?_, ?_⟩
    · simp [ox.1, oy.1]
    · simpa [ox.1] using d
    · simp [ox.1, ox.2, oy.2]

structure Part where
  support : List Nat
  cost : Nat

def Terminal (dist : Distance) (target : Nat) (part : Part) : Prop :=
  ∃ v, Build dist part.support v part.cost ∧ dist v target = part.support.length

/-- The four possible local constructions when the final jump is at most three. -/
inductive Small (dist : Distance) (target : Nat) : Part → Prop
  | single {z : Nat} : dist z target = 1 → Small dist target ⟨[z], 0⟩
  | edge {y z : Nat} : dist y z = 1 → dist z target = 2 → Small dist target ⟨[y,z], 1⟩
  | fork {x y z : Nat} : dist x z = 1 → dist y z = 1 → dist z target = 3 →
      Small dist target ⟨[x,y,z], 2⟩
  | chain {x y z : Nat} : dist x y = 1 → dist y z = 2 → dist z target = 3 →
      Small dist target ⟨[x,y,z], 3⟩

theorem Small.terminal {dist : Distance} {target : Nat} {piece : Part}
    (h : Small dist target piece) : Terminal dist target piece := by
  cases h with
  | single d => exact ⟨_, Build.singleton _, d⟩
  | edge d e => exact ⟨_, Build.join (Build.singleton _) (Build.singleton _) d, e⟩
  | fork d e f =>
    exact ⟨_, Build.join (Build.singleton _) (Build.join (Build.singleton _) (Build.singleton _) e) d, f⟩
  | chain d e f =>
    exact ⟨_, Build.join (Build.join (Build.singleton _) (Build.singleton _) d) (Build.singleton _) e, f⟩

theorem terminal_small {dist : Distance} {target : Nat} {piece : Part}
    (h : Terminal dist target piece) (cap : ∀ v, dist v target ≤ 3) : Small dist target piece := by
  rcases piece with ⟨support, cost⟩
  obtain ⟨root, built, last⟩ := h
  change Build dist support root cost at built
  change dist root target = support.length at last
  have limit := cap root
  cases built with
  | singleton v => exact Small.single last
  | @join xs ys x y a b hx hy d =>
    have px := hx.positive
    have py := hy.positive
    rw [List.length_append] at last
    by_cases sx : xs.length = 1
    · rcases hx.one sx with ⟨rfl, rfl⟩
      by_cases sy : ys.length = 1
      · rcases hy.one sy with ⟨rfl, rfl⟩
        exact Small.edge d (by simpa using last)
      · rcases hy.two (by simp at last; omega) with ⟨u, rfl, hu, rfl⟩
        exact Small.fork d hu (by simpa using last)
    · have sy : ys.length = 1 := by omega
      have tx : xs.length = 2 := by omega
      rcases hy.one sy with ⟨rfl, rfl⟩
      rcases hx.two tx with ⟨u, rfl, hu, rfl⟩
      exact Small.chain hu d (by simpa using last)

def Cover (remaining : List Nat) (valid : Part → Prop) (internal : Nat) : Prop :=
  ∃ parts : List Part, (parts.flatMap Part.support).Perm remaining ∧
    (parts.map Part.cost).sum = internal ∧ ∀ p, p ∈ parts → valid p

/-- For each total internal cost, terminal partitions coincide with exact covers
by the four explicitly listed types. -/
theorem exact_cover {dist : Distance} {target internal : Nat} {remaining : List Nat}
    (cap : ∀ v, dist v target ≤ 3) :
    Cover remaining (Terminal dist target) internal ↔ Cover remaining (Small dist target) internal := by
  constructor
  · rintro ⟨parts, partition, weight, valid⟩
    exact ⟨parts, partition, weight, fun p hp => terminal_small (valid p hp) cap⟩
  · rintro ⟨parts, partition, weight, valid⟩
    exact ⟨parts, partition, weight, fun p hp => (valid p hp).terminal⟩

namespace TreeBranch

def Normal (m : Nat) : Prop := m = 1 ∨ m = 2

variable {Child : Type} (leaves : Child → Nat)

/-- The first two plans use the depth-one vertex alone or with an empty child.
The third sends it with one child and a leaf whose parent is `donor`. -/
inductive Plan : Prop
  | single : (∀ x, Normal (leaves x)) → Plan
  | pair (child : Child) : leaves child = 0 → (∀ x, x ≠ child → Normal (leaves x)) → Plan
  | triple (child donor : Child) :
      (child = donor → leaves child = 1) → (child ≠ donor → leaves child = 0) →
      (child ≠ donor → leaves donor = 2 ∨ leaves donor = 3) →
      (∀ x, x ≠ child → x ≠ donor → Normal (leaves x)) → Plan

def Criterion : Prop := (∀ x, Normal (leaves x)) ∨
  ∃ zero, leaves zero = 0 ∧
    ((∀ x, x ≠ zero → Normal (leaves x)) ∨
      ∃ high, high ≠ zero ∧ leaves high = 3 ∧
        ∀ x, x ≠ zero → x ≠ high → Normal (leaves x))

theorem classify : Plan leaves ↔ Criterion leaves := by
  classical
  constructor
  · intro h
    cases h with
    | single normal => exact Or.inl normal
    | pair child zero normal => exact Or.inr ⟨child, zero, Or.inl normal⟩
    | triple child donor same diff large normal =>
      by_cases eq : child = donor
      · subst donor
        left
        intro x
        by_cases ex : x = child
        · exact Or.inl (ex.symm ▸ same rfl)
        · exact normal x ex ex
      · right
        refine ⟨child, diff eq, ?_⟩
        rcases large eq with two | three
        · left
          intro x nx
          by_cases ex : x = donor
          · exact Or.inr (ex.symm ▸ two)
          · exact normal x nx ex
        · exact Or.inr ⟨donor, Ne.symm eq, three, normal⟩
  · rintro (normal | ⟨zero, hz, baseline | ⟨high, hn, hh, other⟩⟩)
    · exact .single normal
    · exact .pair zero hz baseline
    · exact .triple zero high (fun eq => False.elim (hn eq.symm)) (fun _ => hz)
        (fun _ => Or.inr hh) other

end TreeBranch

end CupCovers

#print axioms CupCovers.exact_cover
#print axioms CupCovers.TreeBranch.classify
