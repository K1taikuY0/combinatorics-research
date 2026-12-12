import Std

namespace Profiles

/-- Rows of the three colour graphs, the marked tips, and base-four
encodings of the column histories. The last two fields record the
history and edge colour of the preceding column before its update. -/
structure State where
  adj : Array Nat
  tips : Array Nat
  codes : Array Nat
  previous : Nat
  last : Nat
  deriving Inhabited

def start (n : Nat) : State :=
  ⟨Array.replicate (3*n) 0, #[0,0,0], Array.replicate n 0, 0, 0⟩

def nb (s : State) (v c : Nat) := s.adj[3*v+c]!

def independent (s : State) (n c m : Nat) : Bool := Id.run do
  if m == 0 then return true
  for v in [:n] do
    if m.testBit v && nb s v c &&& m != 0 then return false
  return true

def legal (g : Array Nat) (s : State) (i j c : Nat) : Bool :=
  let t := s.tips[c]!
  if g[i]! == c && g[j]! == c then false
  else if g[i]! == c || g[j]! == c then
    let a := if g[i]! == c then i else j
    let x := if g[i]! == c then j else i
    nb s a c == 0 && !(t.testBit x) && nb s x c &&& t == 0 &&
      independent s g.size c (nb s x c)
  else
    let common := nb s i c &&& nb s j c
    !(t.testBit i && t.testBit j) &&
      (common == 0 || (!(t.testBit i || t.testBit j) && common &&& t == 0)) &&
      independent s g.size c common

def insertEdge (g : Array Nat) (s : State) (i j c : Nat) : State :=
  let bitI := 1 <<< i
  let bitJ := 1 <<< j
  let ai := nb s i c ||| bitJ
  let aj := nb s j c ||| bitI
  let newTip := if g[i]! == c then bitJ else if g[j]! == c then bitI else 0
  let old := s.codes[j]!
  ⟨(s.adj.set! (3*i+c) ai).set! (3*j+c) aj,
    s.tips.set! c (s.tips[c]! ||| newTip),
    s.codes.set! j (4*old+c), old, c⟩

abbrev Pair := Nat × Nat

def edges (n : Nat) : List Pair :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (i < ·)).map fun j => (i,j)

def passes (g : Array Nat) (s : State) (e : Pair) (c : Nat) : Bool :=
  let (i,j) := e
  let same := j > i+1 && g[j]! == g[j-1]! && s.codes[j]! == s.previous
  (!same || s.last ≤ c) && legal g s i j c

def possible (g : Array Nat) : List Pair → State → Bool
  | [], _ => true
  | e :: es, s => [0,1,2].any fun c =>
      passes g s e c && possible g es (insertEdge g s e.1 e.2 c)

/-- An admissible sequence chooses a colour at each step of the ordered search. -/
inductive Completion (g : Array Nat) : List Pair → State → Prop
  | done (s) : Completion g [] s
  | step {e es s c} : c < 3 → passes g s e c = true →
      Completion g es (insertEdge g s e.1 e.2 c) → Completion g (e :: es) s

theorem complete (g : Array Nat) (es : List Pair) (s : State) :
    possible g es s = true ↔ Completion g es s := by
  induction es generalizing s with
  | nil => exact ⟨fun _ => .done s, fun _ => rfl⟩
  | cons e es ih =>
    rw [possible, List.any_eq_true]
    constructor
    · rintro ⟨c, hc, hb⟩
      have h := Bool.and_eq_true _ _ |>.mp hb
      exact .step (c := c) (by simp at hc; omega) h.1 ((ih _).mp h.2)
    · intro h
      cases h with
      | @step _ _ _ c hc valid cont =>
        refine ⟨c, by simp; omega, ?_⟩
        exact (Bool.and_eq_true _ _).mpr ⟨valid, (ih _).mpr cont⟩

def profile (a b c : Nat) : Array Nat :=
  (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2).toArray

def excluded (g : Array Nat) := !(possible g (edges g.size) (start g.size))

theorem no_completion {g : Array Nat} (h : excluded g = true) :
    ¬ Completion g (edges g.size) (start g.size) := by
  intro yes
  simp [excluded, (complete _ _ _).mpr yes] at h

/-- Smaller parts come first during the negative tests. -/
def tests := [profile 1 11 0, profile 2 10 0, profile 3 9 0, profile 4 6 0,
  profile 5 5 0, profile 1 1 8, profile 1 2 7, profile 1 3 5, profile 1 4 4,
  profile 2 2 5, profile 2 3 4, profile 3 3 3]

theorem exhausted : tests.all excluded = true := by native_decide

theorem all_twelve {g : Array Nat} (h : g ∈ tests) :
    ¬ Completion g (edges g.size) (start g.size) :=
  no_completion ((List.all_eq_true.mp exhausted) _ h)

def checkWord (g : Array Nat) : List Pair → List Char → State → Bool
  | [], [], _ => true
  | e :: es, d :: ds, s =>
    let c := d.toNat - '0'.toNat
    '0' ≤ d && c < 3 && legal g s e.1 e.2 c &&
      checkWord g es ds (insertEdge g s e.1 e.2 c)
  | _, _, _ => false

def witness (a b c : Nat) (w : String) : Bool :=
  let g := profile a b c
  checkWord g (edges g.size) w.toList (start g.size)

theorem witnesses :
    witness 10 1 0 "1222211112121121122221221121222110222221112221212222122" ∧
    witness 9 2 0 "2221111222222112210111221222211122112222221221222122220" ∧
    witness 8 3 0 "1211112222212121222211112221221222211222122222222222000" ∧
    witness 5 4 0 "211122222121222112222222220222220000" ∧
    witness 7 1 1 "111211222121221122121222202211121210" ∧
    witness 6 2 1 "221112211112221211221122211222221000" ∧
    witness 4 3 1 "2211221220121122112220002200" ∧
    witness 4 2 2 "2222111221211122112211200000" ∧
    witness 3 3 2 "1122120220211220110010201020" := by native_decide

/-- Cover the infinite lattice of sorted, positive part sizes by boxes
below witnesses and upper orthants above the exclusions. -/
theorem two_sizes (a b : Nat) (ord : b ≤ a) (pos : 0 < b) :
    ((a ≤ 10 ∧ b ≤ 1) ∨ (a ≤ 9 ∧ b ≤ 2) ∨ (a ≤ 8 ∧ b ≤ 3) ∨
     (a ≤ 5 ∧ b ≤ 4)) ↔
    ¬ (11 ≤ a ∨ (10 ≤ a ∧ 2 ≤ b) ∨ (9 ≤ a ∧ 3 ≤ b) ∨
       (6 ≤ a ∧ 4 ≤ b) ∨ (5 ≤ a ∧ 5 ≤ b)) := by omega

theorem three_sizes (a b c : Nat) (ord : c ≤ b) (_ord' : b ≤ a) (pos : 0 < c) :
    ((a ≤ 7 ∧ b ≤ 1 ∧ c ≤ 1) ∨ (a ≤ 6 ∧ b ≤ 2 ∧ c ≤ 1) ∨
     (a ≤ 4 ∧ b ≤ 3 ∧ c ≤ 1) ∨ (a ≤ 4 ∧ b ≤ 2 ∧ c ≤ 2) ∨
     (a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 2)) ↔
    ¬ (8 ≤ a ∨ (7 ≤ a ∧ 2 ≤ b) ∨ (5 ≤ a ∧ 3 ≤ b) ∨ 4 ≤ b ∨
       (5 ≤ a ∧ 2 ≤ c) ∨ (4 ≤ a ∧ 3 ≤ b ∧ 2 ≤ c) ∨ 3 ≤ c) := by omega

end Profiles
