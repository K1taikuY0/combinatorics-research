import Std

namespace DualGridFinite

abbrev Row := List Nat

def gap (a b : Nat) : Nat := (a-b)+(b-a)

def cell (r : Row) (j : Nat) : Nat := r[j]?.getD 0

def step (x y : Nat) : Bool := decide (gap x y ≤ 1)

inductive LaneWalk (width color : Nat) : Nat → List Row → Nat → Prop
  | last {x y : Nat} : gap x y ≤ 1 → LaneWalk width color x [] y
  | next {x j y : Nat} {r : Row} {rest : List Row} :
      j < width → gap x j ≤ 1 → cell r j ≠ color → LaneWalk width color j rest y →
      LaneWalk width color x (r :: rest) y

def walks (width color : Nat) (x y : Nat) : List Row → Bool
  | [] => step x y
  | r :: rest => (List.range width).any fun j =>
      step x j && (cell r j != color) && walks width color j y rest

theorem walks_of_lane {width color x y : Nat} {mid : List Row}
    (w : LaneWalk width color x mid y) : walks width color x y mid = true := by
  induction w with
  | last close => simp [walks, step, close]
  | @next x j y r rest bounded close clean _ ih =>
    rw [walks, List.any_eq_true]
    exact ⟨j, List.mem_range.mpr bounded, by simp [step, close, clean, ih]⟩

def check (width colors : Nat) (x y : Row) (middle : List Row) : Bool :=
  (List.range width).all fun a => (List.range width).all fun b => (List.range colors).all fun c =>
    if gap a b ≤ middle.length + 1 ∧ ((cell x a = c) ↔ (cell y b = c)) then
      walks width c a b middle
    else true

theorem check_of_routes {width colors : Nat} {x y : Row} {mid : List Row}
    (h : ∀ a b c, a < width → b < width → c < colors →
      gap a b ≤ mid.length + 1 → ((cell x a = c) ↔ (cell y b = c)) →
      LaneWalk width c a mid b) : check width colors x y mid = true := by
  simp only [check, List.all_eq_true, List.mem_range]
  intro a ha b hb c hc
  split
  · rename_i good
    exact walks_of_lane (h a b c ha hb hc good.1 good.2)
  · rfl

/-- All rows of length `width` whose cells are in `0,...,colors-1`. -/
def words (colors : Nat) : Nat → List Row
  | 0 => [[]]
  | width + 1 => (words colors width).flatMap fun rest =>
      (List.range colors).map (fun c => c :: rest)

theorem word_mem {colors : Nat} {r : Row} (h : ∀ c ∈ r, c < colors) :
    r ∈ words colors r.length := by
  induction r with
  | nil => simp [words]
  | cons c rest ih =>
    simp only [List.length_cons, words, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨rest, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), c, h c (by simp), rfl⟩

/-- Adding a rightmost row closes windows of spans two, three, and four.
The supplied history is ordered from right to left. -/
def testEnd (width colors : Nat) (r : Row) (hist : List Row) : Bool :=
  let ok₂ := match hist with
    | a :: b :: _ => check width colors b r [a]
    | _ => true
  let ok₃ := match hist with
    | a :: b :: c :: _ => check width colors c r [b,a]
    | _ => true
  let ok₄ := match hist with
    | a :: b :: c :: d :: _ => check width colors d r [c,b,a]
    | _ => true
  ok₂ && ok₃ && ok₄

inductive Valid (width colors : Nat) : List Row → Prop
  | empty : Valid width colors []
  | extend {r : Row} {hist : List Row} :
      r ∈ words colors width → Valid width colors hist →
      testEnd width colors r hist = true → Valid width colors (r :: hist)

/-- The exhaustive search prunes a partial array immediately when any closed
window fails, including every color class in the test. -/
def search (width colors : Nat) : Nat → List (List Row)
  | 0 => [[]]
  | count + 1 => (search width colors count).flatMap (fun hist =>
      ((words colors width).filter (fun r => testEnd width colors r hist)).map (· :: hist))

theorem search_complete {width colors : Nat} {hist : List Row}
    (valid : Valid width colors hist) : hist ∈ search width colors hist.length := by
  induction valid with
  | empty => simp [search]
  | @extend r hist row _ good ih =>
    simp only [List.length_cons, search, List.mem_flatMap, List.mem_map, List.mem_filter]
    exact ⟨hist, ih, r, ⟨row, good⟩, rfl⟩

theorem five_by_three : search 3 2 5 = [] := by native_decide

theorem five_by_four : search 4 3 5 = [] := by native_decide

theorem no_width3_two {hist : List Row} (length : hist.length = 5) : ¬ Valid 3 2 hist := by
  intro h
  have includes := search_complete h
  rw [length, five_by_three] at includes
  simp at includes

theorem no_width4_three {hist : List Row} (length : hist.length = 5) : ¬ Valid 4 3 hist := by
  intro h
  have includes := search_complete h
  rw [length, five_by_four] at includes
  simp at includes

def line (width : Nat) (color : Nat → Nat → Nat) (x : Nat) : Row :=
  (List.range width).map (color x)

theorem cell_line {width x j : Nat} {color : Nat → Nat → Nat} (hj : j < width) :
    cell (line width color x) j = color x j := by
  have bound : j < (List.range width).length := by simpa using hj
  simp [cell, line, List.getElem?_eq_getElem bound]

private theorem line_mem {width colors x : Nat} {color : Nat → Nat → Nat}
    (bound : ∀ j, j < width → color x j < colors) :
    line width color x ∈ words colors width := by
  have h : ∀ a ∈ line width color x, a < colors := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact bound j (List.mem_range.mp hj)
  simpa [line] using word_mem h

/-- Necessary strip conditions for horizontal-dominant pairs. During a path
of span `d` each intermediate position belongs to the corresponding row. -/
def Horizontal (width colors : Nat) (color : Nat → Nat → Nat) : Prop :=
  (∀ i j, i < 5 → j < width → color i j < colors) ∧
  (∀ i d a b c, 2 ≤ d → d ≤ 4 → i+d < 5 → a < width → b < width → c < colors →
    gap a b ≤ d → ((color i a = c) ↔ (color (i+d) b = c)) →
    LaneWalk width c a ((List.range' (i+1) (d-1)).map (line width color)) b)

theorem horizontal_has_table {width colors : Nat} {color : Nat → Nat → Nat}
    (h : Horizontal width colors color) :
    Valid width colors [line width color 4, line width color 3, line width color 2,
      line width color 1, line width color 0] := by
  let r := line width color
  have entries (i : Nat) (hi : i < 5) : r i ∈ words colors width :=
    line_mem (fun j hj => h.1 i j hi hj)
  have window (i d : Nat) (dmin : 2 ≤ d) (dmax : d ≤ 4) (span : i+d < 5) :
      check width colors (r i) (r (i+d)) ((List.range' (i+1) (d-1)).map r) = true := by
    apply check_of_routes
    intro a b c ba bb bc close eq
    have close' : gap a b ≤ d := by
      simp only [List.length_map, List.length_range'] at close
      omega
    rw [cell_line ba, cell_line bb] at eq
    exact h.2 i d a b c dmin dmax span ba bb bc close' eq
  have last₄ : testEnd width colors (r 4) [r 3,r 2,r 1,r 0] = true := by
    change (check width colors (r 2) (r 4) [r 3] &&
      check width colors (r 1) (r 4) [r 2,r 3] &&
      check width colors (r 0) (r 4) [r 1,r 2,r 3]) = true
    rw [show check width colors (r 2) (r 4) [r 3] = true from window 2 2 (by decide) (by decide) (by decide),
        show check width colors (r 1) (r 4) [r 2,r 3] = true from window 1 3 (by decide) (by decide) (by decide),
        show check width colors (r 0) (r 4) [r 1,r 2,r 3] = true from window 0 4 (by decide) (by decide) (by decide)]
    rfl
  have last₃ : testEnd width colors (r 3) [r 2,r 1,r 0] = true := by
    change (check width colors (r 1) (r 3) [r 2] &&
      check width colors (r 0) (r 3) [r 1,r 2] && true) = true
    rw [show check width colors (r 1) (r 3) [r 2] = true from window 1 2 (by decide) (by decide) (by decide),
        show check width colors (r 0) (r 3) [r 1,r 2] = true from window 0 3 (by decide) (by decide) (by decide)]
    rfl
  have last₂ : testEnd width colors (r 2) [r 1,r 0] = true := by
    change (check width colors (r 0) (r 2) [r 1] && true && true) = true
    rw [show check width colors (r 0) (r 2) [r 1] = true from window 0 2 (by decide) (by decide) (by decide)]
    rfl
  exact .extend (entries 4 (by decide))
    (.extend (entries 3 (by decide))
      (.extend (entries 2 (by decide))
        (.extend (entries 1 (by decide)) (.extend (entries 0 (by decide)) .empty rfl) rfl)
        last₂)
      last₃)
    last₄

theorem horizontal_no_width3_two (color : Nat → Nat → Nat) : ¬ Horizontal 3 2 color :=
  fun h => no_width3_two rfl (horizontal_has_table h)

theorem horizontal_no_width4_three (color : Nat → Nat → Nat) : ¬ Horizontal 4 3 color :=
  fun h => no_width4_three rfl (horizontal_has_table h)

abbrev Point := Nat × Nat

def points (height width : Nat) : List Point :=
  (List.range height).flatMap (fun x => (List.range width).map (fun y => (x,y)))

def rectDist (a b : Point) : Nat := max (gap a.1 b.1) (gap a.2 b.2)

inductive RectWalk (height width : Nat) (color : Point → Nat) (c : Nat) :
    Point → Point → Nat → Prop
  | end {start goal : Point} : rectDist start goal ≤ 1 → RectWalk height width color c start goal 0
  | step {start via goal : Point} {steps : Nat} :
      via ∈ points height width → rectDist start via ≤ 1 → color via ≠ c →
      RectWalk height width color c via goal steps → RectWalk height width color c start goal (steps+1)

/-- Tests a walk with one more edge than the number of required safe
intermediate vertices. Waiting is allowed in the projected box. -/
def rectWalk (height width : Nat) (color : Point → Nat) (c : Nat) (start goal : Point) : Nat → Bool
  | 0 => decide (rectDist start goal ≤ 1)
  | n+1 => (points height width).any fun p =>
      decide (rectDist start p ≤ 1) && (color p != c) && rectWalk height width color c p goal n

theorem rectWalk_sound {height width c : Nat} {color : Point → Nat} {start goal : Point} {n : Nat}
    (h : rectWalk height width color c start goal n = true) : RectWalk height width color c start goal n := by
  induction n generalizing start with
  | zero => exact .end (of_decide_eq_true h)
  | succ n ih =>
    rw [rectWalk, List.any_eq_true] at h
    obtain ⟨p, hp, h⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    exact .step hp h.1.1 h.1.2 (ih h.2)

def robustCheck (height width colors : Nat) (color : Point → Nat) : Bool :=
  (points height width).all fun s => (points height width).all fun t => (List.range colors).all fun c =>
    if (color s = c) ↔ (color t = c) then
      rectWalk height width color c s t (max 2 (rectDist s t) - 1)
    else true

theorem robustCheck_sound {height width colors : Nat} {color : Point → Nat}
    (passed : robustCheck height width colors color = true) {s t : Point} {c : Nat}
    (hs : s ∈ points height width) (ht : t ∈ points height width) (hc : c < colors)
    (same : (color s = c) ↔ (color t = c)) :
    RectWalk height width color c s t (max 2 (rectDist s t)-1) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp passed s hs) t ht)
    c (List.mem_range.mpr hc)
  exact rectWalk_sound (by simpa [same] using h)

def color33 (p : Point) : Nat := if p ∈ [(0,0),(0,2),(1,1)] then 0 else 1

def color34 (p : Point) : Nat := if p ∈ [(0,0),(0,1),(1,0),(1,2),(2,0),(2,1)] then 0 else 1

theorem robust_33 : robustCheck 3 3 2 color33 = true := by native_decide

theorem robust_34 : robustCheck 3 4 2 color34 = true := by native_decide

end DualGridFinite

#print axioms DualGridFinite.no_width3_two
#print axioms DualGridFinite.no_width4_three
#print axioms DualGridFinite.horizontal_no_width3_two
#print axioms DualGridFinite.horizontal_no_width4_three
#print axioms DualGridFinite.robust_33
#print axioms DualGridFinite.robust_34
