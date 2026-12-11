import Std

namespace TriangleTori

abbrev Point := Nat × Int

def dy (n : Nat) (y w : Int) : Nat :=
  let forward := ((y - w) % (n : Int)).toNat
  min forward (n - forward)

def distance (n : Nat) (p q : Point) : Nat :=
  (if p.1 = q.1 then 0 else 1) + dy n p.2 q.2

def allPairs (test : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (test x) && allPairs test xs

def position (n : Nat) : List Point → Bool
  | [] => true
  | x :: xs =>
    xs.all (fun y => distance n x y != 0) &&
    allPairs (fun y z =>
      let a := distance n x y
      let b := distance n y z
      let c := distance n z x
      a < b + c && b < a + c && c < a + b) xs &&
    position n xs

def choose : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (List.cons x) ++ choose (k + 1) xs

/-- Every list of length k obtained by dropping entries is enumerated. -/
theorem sublist_mem_choose {xs ys : List α} (h : ys.Sublist xs) :
    ys ∈ choose ys.length xs := by
  induction h with
  | slnil => simp [choose]
  | @cons left right a h ih =>
    cases left with
    | nil => simp [choose]
    | cons b tail => exact List.mem_append.mpr (Or.inr ih)
  | cons₂ a h ih =>
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, ih, rfl⟩))

def freeVertices (n : Nat) : List Point :=
  ((List.range 3).flatMap fun x => (List.range n).map fun (y : Nat) => (x, (y : Int))).filter
    fun point => point != (0, 0) && point != (0, 1)

def obstructed (n k : Nat) : Bool :=
  (choose (k - 1) (freeVertices n)).all fun rest =>
    !(position n ((0, 0) :: rest) && position n ((0, 1) :: rest))

theorem small_obstructions :
    obstructed 3 4 = true ∧ obstructed 4 4 = true ∧
    obstructed 5 5 = true ∧ obstructed 6 5 = true := by
  native_decide

/-- Soundness of a successful finite obstruction check. -/
theorem obstruction_blocks {n k : Nat} (cert : obstructed n k = true)
    {rest : List Point} (available : rest.Sublist (freeVertices n))
    (count : rest.length = k - 1) :
    ¬ (position n ((0, 0) :: rest) = true ∧ position n ((0, 1) :: rest) = true) := by
  have listed := sublist_mem_choose available
  rw [count] at listed
  have proof := List.all_eq_true.mp cert rest listed
  rintro ⟨before, after⟩
  simp [before, after] at proof

inductive Direction where
  | xPlus | xMinus | yPlus | yMinus

open Direction

def move (p : Point) : Direction → Point
  | xPlus => ((p.1 + 1) % 3, p.2)
  | xMinus => ((p.1 + 2) % 3, p.2)
  | yPlus => (p.1, p.2 + 1)
  | yMinus => (p.1, p.2 - 1)

abbrev Command := Nat × Direction

def histories (state : List Point) : List Command → List (List Point)
  | [] => [state]
  | (i, d) :: remaining => state :: histories (state.modify i (fun p => move p d)) remaining

def checked (n : Nat) (initial : List Point) (commands : List Command) (endMove : Direction) :
    Bool :=
  let states := histories initial commands
  commands.all (fun (i, _) => i < initial.length) && states.all (position n) &&
    states.getLast? == some (initial.map fun p => move p endMove)

def abc (n : Nat) : List Point := [(0, 0), (2, 1), (2, (n : Int) - 1)]
def fourFive : List Point := [(0,0), (1,4), (2,1), (2,3)]
def fourSix : List Point := [(1,3), (1,5), (2,1), (2,4)]
def five (half : Nat) : List Point := [(0,0), (1,1), (2,2), (0,half), (1,half+1)]

def smallX : List Command := [(0,xPlus), (1,xPlus), (2,xPlus)]
def smallY : List Command := [(1,xMinus), (0,yPlus), (1,yPlus), (2,yPlus), (1,xPlus)]
def fiveX : List Command := [(3,xPlus), (1,xPlus), (0,xPlus), (2,xPlus)]
def sixX : List Command := [(2,xPlus), (3,xPlus), (0,xPlus), (1,xPlus)]
def fourY : List Command := [(1,yPlus), (2,yPlus), (3,yPlus), (0,yPlus)]
def oddX : List Command :=
  [(0,yMinus), (1,yMinus), (4,xPlus), (3,xPlus), (2,xPlus), (1,xPlus), (0,xPlus), (1,yPlus), (0,yPlus)]
def evenX : List Command :=
  [(0,yMinus), (2,yPlus), (4,yPlus), (4,xPlus), (3,xPlus), (2,xPlus), (1,xPlus),
   (0,xPlus), (0,yPlus), (4,yMinus), (2,yMinus)]
def eightX : List Command :=
  [(2,yPlus), (4,yPlus), (4,xPlus), (2,yMinus), (0,yMinus), (3,xPlus), (1,yMinus),
   (4,yMinus), (2,xPlus), (0,yMinus), (3,yMinus), (1,xPlus), (1,yPlus), (3,yPlus),
   (0,yPlus), (0,xPlus), (0,yPlus)]
def sevenY : List Command := [(4,yPlus), (3,yPlus), (2,yPlus), (1,yPlus), (0,yPlus)]
def largeY : List Command := [(2,yPlus), (1,yPlus), (4,yPlus), (0,yPlus), (3,yPlus)]

theorem finite_certificates :
    checked 3 (abc 3) smallX xPlus = true ∧
    checked 3 (abc 3) smallY yPlus = true ∧
    checked 4 (abc 4) smallX xPlus = true ∧
    checked 4 (abc 4) smallY yPlus = true ∧
    checked 5 fourFive fiveX xPlus = true ∧
    checked 5 fourFive fourY yPlus = true ∧
    checked 6 fourSix sixX xPlus = true ∧
    checked 6 fourSix fourY yPlus = true ∧
    checked 7 (five 3) oddX xPlus = true ∧
    checked 7 (five 3) sevenY yPlus = true ∧
    checked 8 (five 4) eightX xPlus = true ∧
    checked 8 (five 4) largeY yPlus = true ∧
    checked 9 (five 4) oddX xPlus = true ∧
    checked 9 (five 4) largeY yPlus = true ∧
    checked 10 (five 5) evenX xPlus = true ∧
    checked 10 (five 5) largeY yPlus = true := by
  native_decide

def gap (x y : Bool) (extra : Nat) : Nat := if x = y then 0 else extra

theorem gap_triangle (x y z : Bool) (extra : Nat) :
    gap x z extra ≤ gap x y extra + gap y z extra := by
  cases x <;> cases y <;> cases z <;> simp [gap]

/-- The strict inequalities of a general-position triple survive a uniform
increase in the distances between different bands. -/
theorem strict_triangle_lifts {a b c extra : Nat} {x y z : Bool} (strict : a < b + c) :
    a + gap x z extra < b + gap x y extra + (c + gap y z extra) := by
  have bound := gap_triangle x y z extra
  omega

/-- Before taking residues, the shorter arc length between two raw
coordinates at distance d is min(d, circumference - d). If both possible
arc lengths increase by t, their minimum increases by t. -/
theorem both_arc_lengths_lift (a b t : Nat) :
    min (a + t) (b + t) = min a b + t := by
  omega

end TriangleTori

#print axioms TriangleTori.obstruction_blocks
#print axioms TriangleTori.small_obstructions
#print axioms TriangleTori.finite_certificates
#print axioms TriangleTori.strict_triangle_lifts
#print axioms TriangleTori.both_arc_lengths_lift
