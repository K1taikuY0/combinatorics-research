import Std

namespace CupReplay

abbrev State := Array Nat
abbrev Step := Nat × Nat

def cups (s : State) (v : Nat) : Nat := s[v]?.getD 0

def start (n : Nat) : State := (Array.replicate (n + 1) 1).setIfInBounds 0 0

def merge (s : State) (v w : Nat) : State :=
  (s.setIfInBounds v 0).setIfInBounds w (cups s v + cups s w)

def legal (dist : Nat → Nat → Nat) (n : Nat) (s : State) (v w : Nat) : Prop :=
  0 < v ∧ v ≤ n ∧ 0 < w ∧ w ≤ n ∧ v ≠ w ∧
  0 < cups s v ∧ 0 < cups s w ∧ cups s v = dist v w

instance (dist : Nat → Nat → Nat) (n : Nat) (s : State) (v w : Nat) :
    Decidable (legal dist n s v w) := by unfold legal; infer_instance

inductive Play (dist : Nat → Nat → Nat) (n : Nat) : State → State → Prop
  | stay (s : State) : Play dist n s s
  | move {s t : State} {v w : Nat} :
    legal dist n s v w → Play dist n (merge s v w) t → Play dist n s t

def replay (dist : Nat → Nat → Nat) (n : Nat) : List Step → State → Option State
  | [], s => some s
  | (v, w) :: rest, s =>
    if legal dist n s v w then replay dist n rest (merge s v w) else none

theorem replay_sound {dist : Nat → Nat → Nat} {n : Nat} {steps : List Step}
    {s t : State} (h : replay dist n steps s = some t) : Play dist n s t := by
  induction steps generalizing s with
  | nil =>
    have : s = t := Option.some.inj h
    subst t
    exact Play.stay s
  | cons pair rest ih =>
    obtain ⟨v, w⟩ := pair
    change (if legal dist n s v w then replay dist n rest (merge s v w) else none) = some t at h
    split at h
    · rename_i valid
      exact Play.move valid (ih h)
    · contradiction

def Stacked (n r : Nat) (s : State) : Prop :=
  cups s r = n ∧ ∀ v : Fin (n + 1), v.val ≠ r → cups s v = 0

instance (n r : Nat) (s : State) : Decidable (Stacked n r s) := by unfold Stacked; infer_instance

def Stackable (dist : Nat → Nat → Nat) (n r : Nat) : Prop :=
  ∃ s, Play dist n (start n) s ∧ Stacked n r s

def checks (dist : Nat → Nat → Nat) (n r : Nat) (steps : List Step) : Bool :=
  match replay dist n steps (start n) with
  | none => false
  | some s => decide (Stacked n r s)

theorem checks_sound {dist : Nat → Nat → Nat} {n r : Nat} {steps : List Step}
    (h : checks dist n r steps = true) : Stackable dist n r := by
  unfold checks at h
  split at h
  · contradiction
  · rename_i s result
    exact ⟨s, replay_sound result, of_decide_eq_true h⟩

/-- Vertices are heap indices. The leading one precedes the root-to-vertex bits. -/
def depth (v : Nat) : Nat := v.log2

def path (v : Nat) : List Bool :=
  (List.range (depth v)).map (fun i => v.testBit (depth v - 1 - i))

/-- The path via the longest common prefix of the two heap labels. -/
def wordDistance : List Bool → List Bool → Nat
  | [], ys => ys.length
  | xs, [] => xs.length
  | x :: xs, y :: ys => if x = y then wordDistance xs ys else xs.length + ys.length + 2

def treeDistance (v w : Nat) : Nat := wordDistance (path v) (path w)

def order (h : Nat) : Nat := 2 ^ (h + 1) - 1

/-- Flip the first `min (depth v) (depth t)` bits according to the path of `t`. -/
def orient (t v : Nat) : Nat :=
  let d := depth t
  let k := depth v
  let mask := t - 2 ^ d
  v ^^^ (if d ≤ k then mask <<< (k - d) else mask >>> (d - k))

def orientSteps (t : Nat) (steps : List Step) : List Step :=
  steps.map (fun (v, w) => (orient t v, orient t w))

end CupReplay
