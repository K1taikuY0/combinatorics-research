import Std

namespace StrongGrid

abbrev Point (k : Nat) := Fin k → Nat

def Inside (width : Point k) (x : Point k) : Prop := ∀ i, x i < width i

def Near (a b : Nat) : Prop := a ≤ b + 1 ∧ b ≤ a + 1

def Step (x y : Point k) : Prop := ∀ i, Near (x i) (y i)

def dist (a b : Nat) : Nat := max (a-b) (b-a)

def Schedule (width x y : Point k) (d : Nat) (path : Nat → Point k) : Prop :=
  path 0 = x ∧ path d = y ∧ (∀ j, j ≤ d → Inside width (path j)) ∧
    ∀ j, j < d → Step (path j) (path (j+1))

def Tight (x y : Point k) (d : Nat) : Prop :=
  (∀ i, dist (x i) (y i) ≤ d) ∧ ∃ i, dist (x i) (y i) = d

def Visible (width : Point k) (s : Point k → Prop) (x y : Point k) : Prop :=
  ∃ d path, Tight x y d ∧ Schedule width x y d path ∧ ∀ j, 0 < j → j < d → ¬ s (path j)

private theorem tight_exists {x y : Point k} (i : Fin k) : ∃ d, Tight x y d := by
  let values := List.ofFn (fun j : Fin k => dist (x j) (y j))
  have hm : dist (x i) (y i) ∈ values := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hs := List.isSome_max?_of_mem hm
  cases e : values.max? with
  | none => simp [e] at hs
  | some d =>
    obtain ⟨take, largest⟩ := List.max?_eq_some_iff'.mp e
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp take
    exact ⟨d, fun l => largest _ (List.mem_ofFn.mpr ⟨l, rfl⟩), j, hj⟩

private theorem dist_le {a b d : Nat} : dist a b ≤ d ↔ a ≤ b+d ∧ b ≤ a+d := by
  unfold dist
  rw [Nat.max_le]
  omega

private def progress (a b j : Nat) : Nat :=
  if a ≤ b then min b (a+j) else max b (a-j)

private theorem progress_zero (a b : Nat) : progress a b 0 = a := by
  unfold progress
  split <;> omega

private theorem progress_end {a b d : Nat} (reach : dist a b ≤ d) : progress a b d = b := by
  have z := dist_le.mp reach
  unfold progress
  split <;> omega

private theorem progress_bound (a b j : Nat) : progress a b j ≤ max a b := by
  unfold progress
  split <;> omega

private theorem progress_step (a b j : Nat) : Near (progress a b j) (progress a b (j+1)) := by
  unfold progress Near
  split <;> omega

private def clamp (l h z : Nat) : Nat := max l (min h z)

private theorem clamp_near {l h a b : Nat} (step : Near a b) : Near (clamp l h a) (clamp l h b) := by
  unfold clamp Near at *
  omega

private theorem clamp_end_near {l h a b : Nat} (valid : l ≤ h) (step : Near a b)
    (low : l ≤ a+1) (high : a ≤ h+1) : Near a (clamp l h b) := by
  unfold clamp Near at *
  omega

/-- On one selected axis the interior of a shortest path can be clamped to
an interval, provided both endpoints are at most one step from it. -/
theorem interval_route {width x y : Point k} (axis : Fin k) (xh : Inside width x) (yh : Inside width y)
    {l h : Nat} (interval : l ≤ h) (fits : h < width axis)
    (xlow : l ≤ x axis+1) (xhigh : x axis ≤ h+1)
    (ylow : l ≤ y axis+1) (yhigh : y axis ≤ h+1) :
    Visible width (fun p => p axis < l ∨ h < p axis) x y := by
  classical
  obtain ⟨d, tight⟩ := tight_exists (x := x) (y := y) axis
  let route : Nat → Point k := fun j i =>
    if j = 0 then x i else if j = d then y i else
      if i = axis then clamp l h (progress (x i) (y i) j) else progress (x i) (y i) j
  refine ⟨d, route, tight, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · funext i
    simp [route]
  · funext i
    by_cases empty : d = 0
    · have z := dist_le.mp (tight.1 i)
      have same : x i = y i := by omega
      simp [route, empty, same]
    · simp [route, empty]
  · intro j _ i
    unfold route
    split
    · exact xh i
    split
    · exact yh i
    split
    · rename_i eq
      subst i
      unfold clamp
      omega
    · have bound := progress_bound (x i) (y i) j
      have a := xh i
      have b := yh i
      omega
  · intro j step i
    have basic := progress_step (x i) (y i) j
    have atEnd := progress_end (tight.1 i)
    by_cases first : j = 0
    · subst j
      rw [progress_zero] at basic
      by_cases adjacent : d = 1
      · have within := dist_le.mp (tight.1 i)
        simp [route, adjacent, Near]
        omega
      · by_cases same : i = axis
        · subst i
          simpa [route, show 1 ≠ d by omega] using clamp_end_near interval basic xlow xhigh
        · simpa [route, same, show 1 ≠ d by omega] using basic
    · by_cases last : j+1 = d
      · rw [last, atEnd] at basic
        by_cases same : i = axis
        · subst i
          have rev : Near (y axis) (progress (x axis) (y axis) j) := ⟨basic.2,basic.1⟩
          have toward := clamp_end_near interval rev ylow yhigh
          have reversed := And.intro toward.2 toward.1
          simpa [route, first, last, show j ≠ d by omega, show d ≠ 0 by omega, Near] using reversed
        · simpa [route, first, last, same, show j ≠ d by omega, show d ≠ 0 by omega] using basic
      · by_cases same : i = axis
        · subst i
          simpa [route, first, last, show j ≠ d by omega] using
            (clamp_near (l := l) (h := h) basic)
        · simpa [route, first, last, same, show j ≠ d by omega] using basic
  · intro j positive bound hit
    have hs : l ≤ route j axis ∧ route j axis ≤ h := by
      simp [route, show j ≠ 0 by omega, show j ≠ d by omega, clamp]
      omega
    change route j axis < l ∨ h < route j axis at hit
    omega

def Total (width : Point k) (s : Point k → Prop) : Prop :=
  ∀ x y, Inside width x → Inside width y → Visible width s x y

def Outer (width : Point k) (s : Point k → Prop) : Prop :=
  ∀ x y, Inside width x → Inside width y → s x ∨ s y → Visible width s x y

private theorem visible_mono {width x y : Point k} {a b : Point k → Prop} (h : Visible width b x y)
    (inclusion : ∀ p, a p → b p) : Visible width a x y := by
  obtain ⟨d, route, tight, schedule, avoids⟩ := h
  exact ⟨d, route, tight, schedule, fun j lo hi ha => avoids j lo hi (inclusion _ ha)⟩

theorem total_layer {width : Point k} (axis : Fin k) (two : width axis = 2) (color : Fin 2) :
    Total width (fun p => p axis = color.val) := by
  intro x y hx hy
  let a := 1 - color.val
  have bit := color.isLt
  have xw := hx axis
  have yw := hy axis
  apply visible_mono (interval_route axis hx hy (l := a) (h := a) (Nat.le_refl _)
    (by dsimp [a]; omega) (by dsimp [a]; omega) (by dsimp [a]; omega)
    (by dsimp [a]; omega) (by dsimp [a]; omega))
  intro p hp
  dsimp [a]
  change p axis = color.val at hp
  omega

theorem outer_interior_layer {width : Point k} (axis : Fin k) {color : Nat}
    (lo : 0 < color) (hi : color + 1 < width axis) : Outer width (fun p => p axis = color) := by
  intro x y hx hy near
  have xn := hx axis
  have yn := hy axis
  by_cases low : x axis < color ∨ y axis < color
  · apply visible_mono (interval_route axis hx hy (l := 0) (h := color-1)
      (by omega) (by omega) (by omega) ?_ (by omega) ?_)
    · intro p hp
      change p axis = color at hp
      exact Or.inr (by omega)
    · change x axis = color ∨ y axis = color at near
      omega
    · change x axis = color ∨ y axis = color at near
      omega
  · apply visible_mono (interval_route axis hx hy (l := color+1) (h := width axis-1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    intro p hp
    change p axis = color at hp
    exact Or.inl (by omega)

theorem outer_boundary_layer {width : Point k} (axis : Fin k) (three : 3 ≤ width axis) :
    Outer width (fun p => p axis = 0 ∨ p axis + 1 = width axis) := by
  intro x y hx hy _
  have xn := hx axis
  have yn := hy axis
  apply visible_mono (interval_route axis hx hy (l := 1) (h := width axis-2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  intro p hp
  change p axis = 0 ∨ p axis + 1 = width axis at hp
  omega

theorem schedule_coord_bound {width x y : Point k} {d : Nat} {route : Nat → Point k}
    (h : Schedule width x y d route) (i : Fin k) {j : Nat} (within : j ≤ d) :
    route j i ≤ x i + j ∧ y i ≤ route j i + (d-j) := by
  have forward : ∀ j, j ≤ d → route j i ≤ x i + j := by
    intro m
    induction m with
    | zero => simp [h.1]
    | succ m ih =>
      intro mBound
      have last := h.2.2.2 m (by omega) i
      have earlier := ih (by omega)
      unfold Near at last
      omega
  have backward : ∀ m, m ≤ d → y i ≤ route (d-m) i + m := by
    intro m
    induction m with
    | zero => simp [h.2.1]
    | succ m ih =>
      intro mBound
      have prev := ih (by omega)
      have curr := h.2.2.2 (d-(m+1)) (by omega) i
      have calcIndex : d - (m+1) + 1 = d-m := by omega
      rw [calcIndex] at curr
      unfold Near at curr
      omega
  have rew : d-(d-j)=j := by omega
  have q := backward (d-j) (by omega)
  rw [rew] at q
  exact ⟨forward j within, q⟩

/-- All full diagonals are geodesically rigid when every axis is increasing
at the same rate. -/
theorem diagonal_forced {width : Point k} {s t d : Nat} {route : Nat → Point k}
    (rise : t = s+d) (h : Schedule width (fun _ => s) (fun _ => t) d route)
    {j : Nat} (bound : j ≤ d) : route j = fun _ => s+j := by
  funext i
  have constraints := schedule_coord_bound h i bound
  change route j i ≤ s+j ∧ t ≤ route j i + (d-j) at constraints
  omega

theorem visible_diagonal {width : Point k} {S : Point k → Prop}
    {a b c : Nat} (ab : a < b) (bc : b < c) (hit : S (fun _ => b)) :
    ¬ Visible width S (fun _ => a) (fun _ => c) := by
  intro visible
  obtain ⟨d, route, tight, steps, avoids⟩ := visible
  obtain ⟨i, hi⟩ := tight.2
  change dist a c = d at hi
  have dd : c = a+d := by unfold dist at hi; omega
  have eq := diagonal_forced dd steps (j := b-a) (by omega)
  have mid : route (b-a) = fun _ => b := by rw [eq, show a+(b-a)=b by omega]
  exact avoids (b-a) (by omega) (by omega) (mid ▸ hit)

def diagonal (v : Nat) : Point k := fun _ => v

theorem total_obstruction {width : Point k} (wide : ∀ i, 3 ≤ width i)
    {S : Point k → Prop} (hit : S (diagonal 1)) : ¬ Total width S := by
  intro total
  apply visible_diagonal (a := 0) (c := 2) (by decide) (by decide) hit
  exact total _ _ (fun i => by have w := wide i; exact Nat.lt_of_lt_of_le (by decide) w)
    (fun i => by have w := wide i; exact Nat.lt_of_lt_of_le (by decide) w)

theorem outer_diagonal_repetition {width : Point k} {limit a b : Nat}
    (wide : ∀ i, limit ≤ width i) {S : Point k → Prop} (outer : Outer width S)
    (ab : a < b) (bb : b < limit) (ha : S (diagonal a)) (hb : S (diagonal b)) :
    a = 0 ∧ b+1 = limit := by
  have within (v : Nat) (lt : v < limit) : Inside width (diagonal v) :=
    fun i => Nat.lt_of_lt_of_le lt (wide i)
  constructor
  · apply Nat.eq_zero_of_not_pos
    intro ap
    have no := visible_diagonal (width := width) (a := 0) (c := b) ap ab ha
    exact no (outer _ _ (within _ (by omega)) (within _ bb) (Or.inr hb))
  · by_cases eq : b+1 = limit
    · exact eq
    · have no := visible_diagonal (width := width) (a := a) (c := limit-1) ab (by omega) hb
      exact False.elim (no (outer _ _ (within _ (by omega)) (within _ (by omega)) (Or.inl ha)))

def Dual (width : Point k) (s : Point k → Prop) : Prop :=
  ∀ x y, Inside width x → Inside width y → (s x ↔ s y) → Visible width s x y

theorem total_is_outer {width : Point k} {s : Point k → Prop} (h : Total width s) : Outer width s :=
  fun x y hx hy _ => h x y hx hy

theorem total_is_dual {width : Point k} {s : Point k → Prop} (h : Total width s) : Dual width s :=
  fun x y hx hy _ => h x y hx hy

def Colorable (_width : Point k) (valid : (Point k → Prop) → Prop) (q : Nat) : Prop :=
  ∃ c : Point k → Fin q, ∀ a, valid (fun p => c p = a)

theorem outer_upper {width : Point k} (axis : Fin k) (wide : 3 ≤ width axis) :
    Colorable width (Outer width) (width axis-1) := by
  classical
  let palette : Point k → Fin (width axis-1) := fun x =>
    if h : x axis < width axis-1 then ⟨x axis,h⟩ else ⟨0,by omega⟩
  refine ⟨palette, ?_⟩
  intro a x y hx hy selected
  by_cases zero : a.val = 0
  · have correspondence : ∀ p, Inside width p →
        (palette p = a ↔ p axis = 0 ∨ p axis+1 = width axis) := by
      intro p fits
      have v := fits axis
      unfold palette
      split
      · rename_i inside
        rw [Fin.ext_iff]; change p axis = a.val ↔ _
        omega
      · rename_i outside
        rw [Fin.ext_iff]; change 0 = a.val ↔ _
        omega
    have target := outer_boundary_layer axis wide x y hx hy
      (selected.imp (correspondence x hx).mp (correspondence y hy).mp)
    obtain ⟨d, route, hd, legal, avoids⟩ := target
    exact ⟨d, route, hd, legal, fun i lo hi hit =>
      avoids i lo hi ((correspondence (route i) (legal.2.2.1 i (by omega))).mp hit)⟩
  · have correspondence : ∀ p, palette p = a ↔ p axis = a.val := by
      intro p
      have bound := a.isLt
      unfold palette
      split
      · rw [Fin.ext_iff]
      · rename_i outside
        rw [Fin.ext_iff]; change 0 = a.val ↔ _
        omega
    have target := outer_interior_layer axis (color := a.val) (by omega) (by have h := a.isLt; omega)
      x y hx hy (selected.imp (correspondence x).mp (correspondence y).mp)
    exact visible_mono target (fun p => (correspondence p).mp)

private theorem nodup_ofFn {α : Type} {n : Nat} (f : Fin n → α)
    (inj : ∀ {i j}, f i = f j → i = j) : (List.ofFn f).Nodup := by
  induction n with
  | zero => simp [List.ofFn]
  | succ n ih =>
    rw [List.ofFn_succ]
    refine List.nodup_cons.mpr ⟨?_, ih _ (fun eq => Fin.succ_inj.mp (inj eq))⟩
    intro duplicate
    obtain ⟨i, eq⟩ := List.mem_ofFn.mp duplicate
    have equal : i.succ = 0 := inj eq
    have values := congrArg Fin.val equal
    simp at values

private theorem list_bound {α : Type} [DecidableEq α] {xs ys : List α} (nodup : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp nodup
    have mem := sub x (by simp)
    have fit : ∀ y ∈ rest, y ∈ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (by simp [hy]))
    have bound := ih unique fit
    rw [List.length_erase_of_mem mem] at bound
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem outer_lower {width : Point k} {m q : Nat} (wide : ∀ i, m ≤ width i)
    (colors : Colorable width (Outer width) q) : m-1 ≤ q := by
  obtain ⟨c, outer⟩ := colors
  let f : Fin (m-1) → Fin q := fun i => c (diagonal i.val)
  have inj : ∀ {i j}, f i = f j → i = j := by
    intro i j equal
    have ip := i.isLt
    have jp := j.isLt
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt | same | gt
    · have impossible := (outer_diagonal_repetition wide (outer (f i)) lt (by omega) rfl equal.symm).2
      omega
    · exact same
    · have impossible := (outer_diagonal_repetition wide (outer (f j)) gt (by omega) rfl equal).2
      omega
  have bound := list_bound (nodup_ofFn f inj) (ys := List.ofFn (fun i : Fin q => i))
    (fun x _ => List.mem_ofFn.mpr ⟨x,rfl⟩)
  simpa only [List.length_ofFn] using bound

theorem outer_exact {width : Point k} (axis : Fin k) (wide : 3 ≤ width axis)
    (least : ∀ i, width axis ≤ width i) : Colorable width (Outer width) (width axis-1) ∧
    ∀ q, Colorable width (Outer width) q → width axis-1 ≤ q :=
  ⟨outer_upper axis wide, fun _ => outer_lower least⟩

theorem two_color_total {width : Point k} (axis : Fin k) (two : width axis = 2) :
    Colorable width (Total width) 2 := by
  classical
  let palette : Point k → Fin 2 := fun p => ⟨p axis % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨palette, ?_⟩
  intro a x y hx hy
  obtain ⟨d, route, hd, path, avoids⟩ := total_layer axis two a x y hx hy
  refine ⟨d, route, hd, path, ?_⟩
  intro i lo hi hit
  apply avoids i lo hi
  have lt := path.2.2.1 i (by omega) axis
  rw [two] at lt
  have hv : (palette (route i)).val = a.val := congrArg Fin.val hit
  simpa [palette, Nat.mod_eq_of_lt lt] using hv

theorem not_one_color {width : Point k} (axis : Fin k) (long : 3 ≤ width axis)
    (positive : ∀ i, 0 < width i) {valid : (Point k → Prop) → Prop}
    (implies : ∀ S, valid S → ∀ x y, Inside width x → Inside width y → S x → S y → Visible width S x y) :
    ¬ Colorable width valid 1 := by
  rintro ⟨colors, validColors⟩
  let a : Point k := fun _ => 0
  let b : Point k := fun i => if i = axis then 2 else 0
  have aIn : Inside width a := positive
  have bIn : Inside width b := by
    intro i
    by_cases eq : i = axis
    · subst i; simpa [b] using long
    · simpa [b,eq] using positive i
  have all : ∀ x, colors x = (0 : Fin 1) := fun x => Fin.ext (by have v := (colors x).isLt; omega)
  obtain ⟨d, route, hd, _, clean⟩ := implies _ (validColors 0) a b aIn bIn (all a) (all b)
  have lower : 2 ≤ d := by
    have v := hd.1 axis
    simpa [a,b,dist] using v
  exact clean 1 (by decide) (by omega) (all _)

theorem total_impossible {width : Point k} (wide : ∀ i, 3 ≤ width i) (q : Nat) :
    ¬ Colorable width (Total width) q := by
  rintro ⟨palette, colors⟩
  exact total_obstruction wide (S := fun x => palette x = palette (diagonal 1)) rfl (colors _)

theorem dual_diagonal_five {width : Point k} (wide : ∀ i, 5 ≤ width i)
    {S : Point k → Prop} (hit : S (diagonal 2)) : ¬ Dual width S := by
  classical
  intro rule
  have fits (i : Nat) (ix : i < 5) : Inside width (diagonal i) :=
    fun j => Nat.lt_of_lt_of_le ix (wide j)
  have split : ¬ (S (diagonal 1) ↔ S (diagonal 3)) := by
    intro h
    exact visible_diagonal (width := width) (a := 1) (c := 3) (by decide) (by decide) hit
      (rule _ _ (fits 1 (by decide)) (fits 3 (by decide)) h)
  by_cases left : S (diagonal 1)
  · have right : ¬S (diagonal 3) := fun r => split ⟨fun _ => r, fun _ => left⟩
    have outerLeft : ¬ S (diagonal 0) := by
      intro yes
      exact visible_diagonal (width := width) (a := 0) (c := 2) (by decide) (by decide) left
        (rule _ _ (fits 0 (by decide)) (fits 2 (by decide)) ⟨fun _ => hit, fun _ => yes⟩)
    exact visible_diagonal (width := width) (a := 0) (c := 3) (by decide) (by decide) hit
      (rule _ _ (fits 0 (by decide)) (fits 3 (by decide))
        ⟨fun no => False.elim (outerLeft no), fun no => False.elim (right no)⟩)
  · have right : S (diagonal 3) := by
      apply Classical.byContradiction
      intro nr
      exact split ⟨fun no => False.elim (left no), fun no => False.elim (nr no)⟩
    have outerRight : ¬ S (diagonal 4) := by
      intro yes
      exact visible_diagonal (width := width) (a := 2) (c := 4) (by decide) (by decide) right
        (rule _ _ (fits 2 (by decide)) (fits 4 (by decide)) ⟨fun _ => yes, fun _ => hit⟩)
    exact visible_diagonal (width := width) (a := 1) (c := 4) (by decide) (by decide) hit
      (rule _ _ (fits 1 (by decide)) (fits 4 (by decide))
        ⟨fun no => False.elim (left no), fun no => False.elim (outerRight no)⟩)

theorem dual_impossible {width : Point k} (wide : ∀ i, 5 ≤ width i) (q : Nat) :
    ¬ Colorable width (Dual width) q := by
  rintro ⟨palette, colors⟩
  exact dual_diagonal_five wide (S := fun x => palette x = palette (diagonal 2)) rfl (colors _)

end StrongGrid

#print axioms StrongGrid.interval_route
#print axioms StrongGrid.outer_interior_layer
#print axioms StrongGrid.outer_boundary_layer
#print axioms StrongGrid.outer_diagonal_repetition
#print axioms StrongGrid.total_layer
#print axioms StrongGrid.total_obstruction
#print axioms StrongGrid.dual_diagonal_five
#print axioms StrongGrid.outer_exact
#print axioms StrongGrid.two_color_total
#print axioms StrongGrid.total_impossible
#print axioms StrongGrid.dual_impossible
