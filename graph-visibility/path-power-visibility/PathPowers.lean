import Std

namespace PathPowers

def Edge (n k x y : Nat) : Prop := x < n ∧ y < n ∧ x ≠ y ∧ x ≤ y + k ∧ y ≤ x + k

theorem edge_symm {n k x y : Nat} (h : Edge n k x y) : Edge n k y x :=
  ⟨h.2.1, h.1, Ne.symm h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- The list records vertices after the start, including the endpoint. -/
inductive Walk (n k : Nat) : Nat → Nat → List Nat → Prop
  | nil {x : Nat} : x < n → Walk n k x x []
  | cons {x y z : Nat} {rest : List Nat} :
    Edge n k x y → Walk n k y z rest → Walk n k x z (y :: rest)

def Shortest (n k x y : Nat) (path : List Nat) : Prop :=
  Walk n k x y path ∧ ∀ other, Walk n k x y other → path.length ≤ other.length

def Visible (n k : Nat) (S : Nat → Prop) (x y : Nat) : Prop :=
  ∃ path : List Nat, Shortest n k x y path ∧ ∀ z ∈ path, z ≠ y → ¬ S z

def Mutual (n k : Nat) (S : Nat → Prop) : Prop :=
  ∀ x y, x < y → S x → S y → Visible n k S x y

inductive Within (n k : Nat) (S : Nat → Prop) : Nat → Nat → Prop
  | self {x : Nat} : S x → Within n k S x x
  | step {x y z : Nat} : S x → Edge n k x y → Within n k S y z → Within n k S x z

def Connected (n k : Nat) (S : Nat → Prop) : Prop :=
  ∀ x y, S x → S y → Within n k S x y

theorem walk_bound {n k x y : Nat} {path : List Nat} (h : Walk n k x y path) :
    y ≤ x + path.length * k := by
  induction h with
  | nil => simp
  | @cons x y z rest hxy _ ih =>
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    have step := hxy.2.2.2.2
    omega

private theorem straight_walk {n k x : Nat} (positive : 0 < k) (r : Nat)
    (inside : x + r * k < n) : ∃ path : List Nat, Walk n k x (x + r * k) path ∧ path.length = r := by
  induction r generalizing x with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at inside ⊢
    exact ⟨[], .nil inside, rfl⟩
  | succ r ih =>
    have eq : x + (r + 1) * k = x + k + r * k := by rw [Nat.add_mul]; omega
    rw [eq] at inside ⊢
    obtain ⟨path, tail, size⟩ := ih inside
    have next : Edge n k x (x + k) := ⟨by omega, by omega, by omega, by omega, by omega⟩
    exact ⟨(x + k) :: path, .cons next tail, by simp [size]⟩

private theorem tight_walk_member {n k x y i : Nat} {path : List Nat} (h : Walk n k x y path)
    (exactSize : y = x + path.length * k) (atStep : 0 < i ∧ i ≤ path.length) :
    x + i * k ∈ path := by
  induction h generalizing i with
  | nil => simp at atStep; omega
  | @cons x y z rest edge tail ih =>
    have le := walk_bound tail
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at exactSize
    have hxy := edge.2.2.2.2
    have next : y = x + k := by omega
    have remain : z = y + rest.length * k := by omega
    simp only [List.length_cons] at atStep
    cases i with
    | zero => omega
    | succ i =>
      by_cases first : i = 0
      · subst i
        simp [next]
      · apply List.mem_cons_of_mem
        have elt := ih remain (i := i) ⟨by omega, by omega⟩
        have together : x + (i + 1) * k = y + i * k := by rw [Nat.add_mul]; omega
        rwa [together]

private theorem same_residue_difference {k a b : Nat} (positive : 0 < k)
    (ab : a ≤ b) (residue : a % k = b % k) : b = a + (b / k - a / k) * k := by
  have quot : a / k ≤ b / k := (Nat.le_div_iff_mul_le positive).mpr
    (Nat.le_trans (Nat.div_mul_le_self a k) ab)
  have prod := Nat.mul_le_mul_right k quot
  have splitA : a % k + a / k * k = a := by rw [Nat.mul_comm (a / k), Nat.mod_add_div]
  have splitB : b % k + b / k * k = b := by rw [Nat.mul_comm (b / k), Nat.mod_add_div]
  rw [Nat.sub_mul]
  omega

theorem same_residue_triple {n k a b c : Nat} {S : Nat → Prop}
    (positive : 0 < k) (ab : a < b) (bc : b < c) (cn : c < n)
    (r₁ : a % k = b % k) (r₂ : a % k = c % k)
    (sa : S a) (sb : S b) (sc : S c) : ¬ Mutual n k S := by
  intro visible
  let i := b / k - a / k
  let r := c / k - a / k
  have eb : b = a + i * k := same_residue_difference positive (Nat.le_of_lt ab) r₁
  have ec : c = a + r * k := same_residue_difference positive (by omega) r₂
  obtain ⟨route, ⟨walk, shortest⟩, avoid⟩ := visible a c (by omega) sa sc
  have bounded := walk_bound walk
  have lower : r ≤ route.length := by
    by_cases less : route.length < r
    · have h := Nat.mul_lt_mul_of_pos_right less positive
      omega
    · omega
  obtain ⟨straight, direct, len⟩ := straight_walk positive r (by omega : a + r * k < n)
  rw [← ec] at direct
  have upper := shortest straight direct
  have length : route.length = r := by omega
  have pi : 0 < i := by
    apply Nat.pos_of_ne_zero
    intro eq
    rw [eq, Nat.zero_mul, Nat.add_zero] at eb
    omega
  have ir : i ≤ route.length := by
    by_cases more : r < i
    · have mul := Nat.mul_lt_mul_of_pos_right more positive
      omega
    · omega
  have mem := tight_walk_member walk (by rwa [length]) ⟨pi, ir⟩
  rw [← eb] at mem
  exact avoid b mem (Nat.ne_of_lt bc) sb

def Blocks (L gap R x : Nat) : Prop := x < L ∨ (L + gap ≤ x ∧ x < L + gap + R)

private theorem one_step {n k x y : Nat} (h : Edge n k x y) : Shortest n k x y [y] := by
  refine ⟨.cons h (.nil h.2.1), ?_⟩
  intro other g
  cases g with
  | nil => exact False.elim (h.2.2.1 rfl)
  | cons => simp

private theorem two_steps {n k x u y : Nat} (h : Edge n k x u) (g : Edge n k u y)
    (far : x + k < y) : Shortest n k x y [u, y] := by
  refine ⟨.cons h (.cons g (.nil g.2.1)), ?_⟩
  intro other w
  have bound := walk_bound w
  by_cases few : other.length ≤ 1
  · have le := Nat.mul_le_mul_right k few
    simp only [Nat.one_mul] at le
    omega
  · simp
    omega

private theorem three_steps {n k x u v y : Nat} (h : Edge n k x u)
    (g : Edge n k u v) (j : Edge n k v y) (far : x + 2 * k < y) :
    Shortest n k x y [u, v, y] := by
  refine ⟨.cons h (.cons g (.cons j (.nil j.2.1))), ?_⟩
  intro other w
  have bound := walk_bound w
  by_cases few : other.length ≤ 2
  · have le := Nat.mul_le_mul_right k few
    omega
  · simp
    omega

theorem blocks_mutual {n k L gap R : Nat} (left : L ≤ k) (right : R ≤ k)
    (separated : 0 < gap) (jump : gap + 1 ≤ k) (extent : L + gap + R ≤ n)
    (enough : gap = 1 → L + gap + R ≤ 2 * k + 1) : Mutual n k (Blocks L gap R) := by
  intro x y xy mx my
  have xn : x < n := by rcases mx with h | ⟨lo, hi⟩ <;> omega
  have yn : y < n := by rcases my with h | ⟨lo, hi⟩ <;> omega
  by_cases near : y ≤ x + k
  · have e : Edge n k x y := ⟨xn, yn, Nat.ne_of_lt xy, by omega, near⟩
    refine ⟨[y], one_step e, ?_⟩
    intro z hz ne
    simp at hz
    exact False.elim (ne hz)
  · have xleft : x < L := by rcases mx with h | ⟨lo, hi⟩ <;> rcases my with h' | ⟨lo', hi'⟩ <;> omega
    have yright : L + gap ≤ y ∧ y < L + gap + R := by rcases my with h | h <;> omega
    by_cases medium : y ≤ x + 2 * k
    · let u := max L (y - k)
      have ulo : L ≤ u := Nat.le_max_left ..
      have uhi : u < L + gap := by
        dsimp [u]
        exact Nat.max_lt.mpr ⟨by omega, by omega⟩
      have xBound : u ≤ x + k := by
        dsimp [u]
        exact Nat.max_le.mpr ⟨by omega, by omega⟩
      have yBound : y ≤ u + k := by have t := Nat.le_max_right L (y - k); omega
      have a : Edge n k x u := ⟨xn, by omega, by omega, by omega, xBound⟩
      have b : Edge n k u y := ⟨by omega, yn, by omega, by omega, yBound⟩
      refine ⟨[u,y], two_steps a b (by omega), ?_⟩
      intro z hz ne
      simp at hz
      rcases hz with rfl | rfl
      · unfold Blocks
        omega
      · exact False.elim (ne rfl)
    · have two : 2 ≤ gap := by
        by_cases eq : gap = 1
        · have small := enough eq
          omega
        · omega
      let u := L
      let v := L + gap - 1
      have a : Edge n k x u := ⟨xn, by omega, by omega, by omega, by omega⟩
      have b : Edge n k u v := ⟨by omega, by omega, by omega, by omega, by omega⟩
      have c : Edge n k v y := ⟨by omega, yn, by omega, by omega, by omega⟩
      refine ⟨[u,v,y], three_steps a b c (by omega), ?_⟩
      intro z hz ne
      simp at hz
      rcases hz with rfl | rfl | rfl
      · unfold Blocks
        omega
      · unfold Blocks
        omega
      · exact False.elim (ne rfl)

private theorem Within.trans {n k : Nat} {S : Nat → Prop} {x y z : Nat}
    (a : Within n k S x y) (b : Within n k S y z) : Within n k S x z := by
  induction a with
  | self => exact b
  | step hx edge _ ih => exact .step hx edge (ih b)

private theorem Within.symm {n k : Nat} {S : Nat → Prop} {x y : Nat}
    (a : Within n k S x y) : Within n k S y x := by
  induction a with
  | self h => exact .self h
  | @step x y z use edge rest ih =>
    have iy : S y := by cases rest <;> assumption
    exact ih.trans (.step iy (edge_symm edge) (.self use))

private theorem edge_or_equal {n k x y : Nat} {S : Nat → Prop}
    (highX : x < n) (highY : y < n) (xy : x ≤ y + k) (yx : y ≤ x + k)
    (sx : S x) (sy : S y) : Within n k S x y := by
  by_cases eq : x = y
  · subst y
    exact .self sx
  · exact .step sx ⟨highX, highY, eq, xy, yx⟩ (.self sy)

theorem blocks_connected {n k L gap R : Nat} (lp : 0 < L) (rp : 0 < R)
    (left : L ≤ k) (right : R ≤ k) (jump : gap + 1 ≤ k)
    (extent : L + gap + R ≤ n) : Connected n k (Blocks L gap R) := by
  have atLeft : Blocks L gap R (L - 1) := Or.inl (by omega)
  have atRight : Blocks L gap R (L + gap) := Or.inr ⟨by omega, by omega⟩
  have bridge : Within n k (Blocks L gap R) (L + gap) (L - 1) :=
    edge_or_equal (by omega) (by omega) (by omega) (by omega) atRight atLeft
  have toLeft : ∀ x, Blocks L gap R x → Within n k (Blocks L gap R) x (L - 1) := by
    intro x sx
    rcases sx with lo | ⟨lo, hi⟩
    · exact edge_or_equal (by omega) (by omega) (by omega) (by omega) (Or.inl lo) atLeft
    · have here : Within n k (Blocks L gap R) x (L + gap) :=
        edge_or_equal (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨lo, hi⟩) atRight
      exact here.trans bridge
  exact fun x y hx hy => (toLeft x hx).trans (toLeft y hy).symm

private theorem append_disjoint_nodup {xs ys : List Nat} (a : xs.Nodup) (b : ys.Nodup)
    (no : ∀ x ∈ xs, x ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact b
  | cons x xs ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp a
    refine List.nodup_cons.mpr ⟨?_, ih hn (fun z hz => no z (by simp [hz]))⟩
    change x ∉ xs ++ ys
    exact fun h => (List.mem_append.mp h).elim hd (no x (by simp))

def blockList (L gap R : Nat) : List Nat := List.range L ++ List.range' (L + gap) R

@[simp] theorem blockList_members {L gap R x : Nat} :
    x ∈ blockList L gap R ↔ Blocks L gap R x := by
  simp only [blockList, Blocks, List.mem_append, List.mem_range, List.mem_range', Nat.one_mul]
  constructor
  · rintro (lo | ⟨i, hi, rfl⟩)
    · exact Or.inl lo
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (lo | ⟨lo, hi⟩)
    · exact Or.inl lo
    · exact Or.inr ⟨x - (L + gap), by omega, by omega⟩

private theorem count_bound {xs ys : List Nat} (h : ∀ z, xs.count z ≤ ys.count z) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have head := h x
    rw [List.count_cons_self] at head
    have contains := List.count_pos_iff.mp (show 0 < ys.count x by omega)
    have tail : ∀ z, xs.count z ≤ (ys.erase x).count z := by
      intro z
      by_cases e : z = x
      · subst z
        rw [List.count_erase_self]
        omega
      · rw [List.count_erase_of_ne e]
        simpa [List.count_cons, e, Ne.symm e] using h z
    have size := ih tail
    rw [List.length_erase_of_mem contains] at size
    have pos := List.length_pos_of_mem contains
    simp only [List.length_cons]
    omega

private theorem count_of_nodup {xs : List Nat} {z : Nat} (h : xs.Nodup) : xs.count z ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h
    by_cases eq : x = z
    · subst z
      simp [List.count_eq_zero_of_not_mem fresh]
    · simpa [List.count_cons, eq, Ne.symm eq] using ih rest

private theorem forbid_three {n k a b c : Nat} {S : Nat → Prop}
    (kp : 0 < k) (an : a < n) (bn : b < n) (cn : c < n)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h₁ : a % k = b % k) (h₂ : a % k = c % k)
    (sa : S a) (sb : S b) (sc : S c) (mv : Mutual n k S) : False := by
  by_cases ab' : a < b
  · by_cases bc' : b < c
    · exact same_residue_triple kp ab' bc' cn h₁ h₂ sa sb sc mv
    · by_cases ac' : a < c
      · exact same_residue_triple kp ac' (by omega) bn h₂ h₁ sa sc sb mv
      · exact same_residue_triple kp (by omega) ab' bn h₂.symm (h₂.symm.trans h₁) sc sa sb mv
  · by_cases ac' : a < c
    · exact same_residue_triple kp (by omega) ac' cn h₁.symm (h₁.symm.trans h₂) sb sa sc mv
    · by_cases bc' : b < c
      · exact same_residue_triple kp bc' (by omega) an (h₁.symm.trans h₂) h₁.symm sb sc sa mv
      · exact same_residue_triple kp (by omega) (by omega) an (h₂.symm.trans h₁) h₂.symm sc sb sa mv

private theorem filter_residue_length {xs : List Nat} {n k z : Nat}
    (kp : 0 < k) (unique : xs.Nodup) (valid : ∀ x ∈ xs, x < n)
    (mv : Mutual n k (fun v => v ∈ xs)) :
    (xs.filter (fun x => x % k == z)).length ≤ 2 := by
  generalize eq : xs.filter (fun x => x % k == z) = ys
  have nd : ys.Nodup := by rw [← eq]; exact unique.sublist List.filter_sublist
  have info : ∀ x ∈ ys, x ∈ xs ∧ x % k = z := by
    intro x hx
    rw [← eq] at hx
    obtain ⟨mem, test⟩ := List.mem_filter.mp hx
    exact ⟨mem, beq_iff_eq.mp test⟩
  match ys with
  | [] | [_] | [_,_] => simp
  | a :: b :: c :: rest =>
    have ha := info a (by simp)
    have hb := info b (by simp)
    have hc := info c (by simp)
    have aNot := (List.nodup_cons.mp nd).1
    have bNot := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    have diffA : a ≠ b := fun eq => aNot (by simp [eq])
    have diffB : a ≠ c := fun eq => aNot (by simp [eq])
    have diffC : b ≠ c := fun eq => bNot (by simp [eq])
    exact False.elim (forbid_three kp (valid a ha.1) (valid b hb.1) (valid c hc.1)
      diffA diffB diffC (ha.2.trans hb.2.symm) (ha.2.trans hc.2.symm) ha.1 hb.1 hc.1 mv)

theorem residue_bound {xs : List Nat} {n k : Nat} (kp : 0 < k)
    (unique : xs.Nodup) (valid : ∀ x ∈ xs, x < n)
    (mv : Mutual n k (fun v => v ∈ xs)) : xs.length ≤ 2 * k := by
  let mapped := xs.map (· % k)
  let capacity := List.range k ++ List.range k
  have cnt : ∀ z, mapped.count z = (xs.filter (fun x => x % k == z)).length := by
    intro z
    unfold mapped List.count
    rw [List.countP_map, List.countP_eq_length_filter]
    rfl
  have bound : ∀ z, mapped.count z ≤ capacity.count z := by
    intro z
    by_cases lt : z < k
    · have mem := List.mem_range.mpr lt
      have pos := List.count_pos_iff.mpr mem
      have one := count_of_nodup (xs := List.range k) (z := z) List.nodup_range
      have exactOne : (List.range k).count z = 1 := by omega
      have small := filter_residue_length (z := z) kp unique valid mv
      simpa [cnt, capacity, exactOne, List.count_append] using small
    · have absent : z ∉ mapped := by
        intro hz
        obtain ⟨x, _, eq⟩ := List.mem_map.mp hz
        exact lt (eq ▸ Nat.mod_lt x kp)
      simp [List.count_eq_zero_of_not_mem absent]
  have done := count_bound bound
  simpa [mapped, capacity, Nat.two_mul] using done

private theorem subset_count {xs ys : List Nat} (unique : xs.Nodup)
    (fits : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  apply count_bound
  intro a
  by_cases mem : a ∈ xs
  · have small := count_of_nodup (z := a) unique
    have pos := List.count_pos_iff.mpr (fits a mem)
    omega
  · simp [List.count_eq_zero_of_not_mem mem]

private theorem not_full {n k : Nat} {xs : List Nat} (short : k + 1 < n)
    (mv : Mutual n k (fun v => v ∈ xs)) : ∃ z, z < n ∧ z ∉ xs := by
  apply Classical.byContradiction
  intro h
  have all : ∀ z, z < n → z ∈ xs := fun z zn => Classical.byContradiction
    (fun absent => h ⟨z, zn, absent⟩)
  obtain ⟨path, ⟨route, _⟩, avoid⟩ := mv 0 (k + 1) (by omega) (all 0 (by omega)) (all _ short)
  cases route with
  | @cons _ u _ tail edge _ =>
    have near := edge.2.2.2.2
    exact avoid u (by simp) (by omega) (all u edge.2.1)

def Optimum (n k : Nat) : Nat := if n ≤ k + 1 then n else min (n - 1) (2 * k)

theorem optimal_upper {n k : Nat} {xs : List Nat} (kp : 0 < k)
    (unique : xs.Nodup) (fits : ∀ x ∈ xs, x < n) (mv : Mutual n k (fun v => v ∈ xs)) :
    xs.length ≤ Optimum n k := by
  unfold Optimum
  split
  · have card := subset_count unique (ys := List.range n)
      (fun a ha => List.mem_range.mpr (fits a ha))
    simpa using card
  · rename_i small
    obtain ⟨z, zn, absent⟩ := not_full (by omega : k + 1 < n) mv
    have card := subset_count unique (ys := (List.range n).erase z) (by
      intro a ha
      have ne : a ≠ z := fun eq => absent (eq ▸ ha)
      exact (List.mem_erase_of_ne ne).mpr (List.mem_range.mpr (fits a ha)))
    rw [List.length_erase_of_mem (List.mem_range.mpr zn), List.length_range] at card
    exact Nat.le_min.mpr ⟨card, residue_bound kp unique fits mv⟩

private theorem prefix_clique {n k m : Nat} (extent : m ≤ n) (distance : m ≤ k + 1) :
    Mutual n k (fun v => v ∈ List.range m) ∧ Connected n k (fun v => v ∈ List.range m) := by
  constructor
  · intro x y xy hx hy
    have xm := List.mem_range.mp hx
    have ym := List.mem_range.mp hy
    refine ⟨[y], one_step ⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
    intro z hz ne
    simp at hz
    exact False.elim (ne hz)
  · intro x y hx hy
    have xm := List.mem_range.mp hx
    have ym := List.mem_range.mp hy
    exact edge_or_equal (by omega) (by omega) (by omega) (by omega) hx hy

theorem optimal_connected_witness {n k : Nat} (kp : 0 < k) :
    ∃ xs : List Nat, xs.Nodup ∧ (∀ x ∈ xs, x < n) ∧ xs.length = Optimum n k ∧
      Mutual n k (fun v => v ∈ xs) ∧ Connected n k (fun v => v ∈ xs) := by
  by_cases complete : n ≤ k + 1
  · obtain ⟨mv, connected⟩ := prefix_clique (n := n) (k := k) (Nat.le_refl n) complete
    exact ⟨List.range n, List.nodup_range, fun x hx => List.mem_range.mp hx,
      by simp [Optimum, complete], mv, connected⟩
  · by_cases one : k = 1
    · obtain ⟨mv, connected⟩ := prefix_clique (n := n) (k := k) (m := 2) (by omega) (by omega)
      have large : ¬ n ≤ 2 := by omega
      exact ⟨List.range 2, List.nodup_range, fun x hx => Nat.lt_of_lt_of_le (List.mem_range.mp hx) (by omega),
        by simp [Optimum, large, one]; omega, mv, connected⟩
    · let m := min (n - 1) (2 * k)
      let R := m - k
      have left : k ≤ m := by dsimp [m]; omega
      have more : 0 < R := by dsimp [R, m]; omega
      have right : R ≤ k := by dsimp [R, m]; omega
      have sum : k + R = m := by dsimp [R]; omega
      have extent : k + 1 + R ≤ n := by dsimp [m] at sum; omega
      have mv := blocks_mutual (gap := 1) (Nat.le_refl k) right (by decide) (by omega) extent
        (fun _ => by omega)
      have connected := blocks_connected (gap := 1) kp more (Nat.le_refl k) right (by omega) extent
      have unique : (blockList k 1 R).Nodup := by
        apply append_disjoint_nodup List.nodup_range (List.nodup_range')
        intro x hx hr
        obtain ⟨i, _, eq⟩ := List.mem_range'.mp hr
        have h := List.mem_range.mp hx
        omega
      refine ⟨blockList k 1 R, unique, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have loc := blockList_members.mp hx
        rcases loc with lo | ⟨lo, hi⟩ <;> omega
      · simpa [blockList, Optimum, complete, m] using sum
      · intro x y xy hx hy
        obtain ⟨route, shortest, clean⟩ := mv x y xy (blockList_members.mp hx) (blockList_members.mp hy)
        exact ⟨route, shortest, fun z hz distinct zIn => clean z hz distinct (blockList_members.mp zIn)⟩
      · have memberships : (fun x => x ∈ blockList k 1 R) = Blocks k 1 R := by
          funext x
          exact propext blockList_members
        rwa [memberships]

end PathPowers

#print axioms PathPowers.same_residue_triple
#print axioms PathPowers.blocks_mutual
#print axioms PathPowers.optimal_upper
#print axioms PathPowers.optimal_connected_witness
