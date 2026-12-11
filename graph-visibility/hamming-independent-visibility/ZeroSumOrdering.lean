import Std

/-! Reordering short zero-sum sequences. The arithmetic interface asks for a
lower bound on the order of each nonzero residue. -/

namespace ZeroSumOrdering

def PrefixSafe (q : Nat) (xs : List Nat) : Prop :=
  ∀ k, 0 < k → k < xs.length → ¬ q ∣ (xs.take k).sum

def SuffixSafe (q : Nat) (xs : List Nat) : Prop :=
  ∀ k, 0 < k → k < xs.length → ¬ q ∣ (xs.drop k).sum

def Order (q a d : Nat) : Prop := 0 < d ∧ q ∣ d * a ∧ ∀ k, 0 < k → k < d → ¬ q ∣ k * a

private theorem sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

private theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_comm, Nat.add_left_comm]
  | trans _ _ ih ih₂ => exact ih.trans ih₂

private theorem sum_split (xs : List Nat) (i : Nat) :
    (xs.take i).sum + (xs.drop i).sum = xs.sum := by
  rw [← sum_append, List.take_append_drop]

private theorem prefix_of_suffix {q : Nat} {xs : List Nat} (total : q ∣ xs.sum)
    (safe : SuffixSafe q xs) : PrefixSafe q xs := by
  intro k pos lt head
  have hs := sum_split xs k
  have tail := Nat.dvd_sub total head
  have eq : xs.sum - (xs.take k).sum = (xs.drop k).sum := by omega
  rw [eq] at tail
  exact safe k pos lt tail

private theorem short_min {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ d, P d ∧ ∀ k, k < d → ¬ P k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ k, k < n ∧ P k
    · obtain ⟨k, lt, hk⟩ := small
      exact ih k lt hk
    · exact ⟨n, h, fun k lt hk => small ⟨k, lt, hk⟩⟩

theorem order_exists (q a : Nat) (positive : 0 < q) : ∃ d, Order q a d := by
  have test : 0 < q ∧ q ∣ q * a := ⟨positive, ⟨a, rfl⟩⟩
  obtain ⟨d, hd, min⟩ := short_min (P := fun k => 0 < k ∧ q ∣ k * a) test
  exact ⟨d, hd.1, hd.2, fun k pos lt div => min k lt ⟨pos, div⟩⟩

private theorem erase_sum {xs : List Nat} {a : Nat} (mem : a ∈ xs) :
    xs.sum = a + (xs.erase a).sum := sum_perm (List.perm_cons_erase mem)

private theorem constant_of_blocked {q : Nat} {xs : List Nat}
    (residue : ∀ a ∈ xs, 0 < a ∧ a < q)
    (blocked : ∀ a ∈ xs, q ∣ (xs.erase a).sum)
    {a b : Nat} (ha : a ∈ xs) (hb : b ∈ xs) : a = b := by
  have ra := residue a ha
  have rb := residue b hb
  have da := Nat.dvd_iff_mod_eq_zero.mp (blocked a ha)
  have db := Nat.dvd_iff_mod_eq_zero.mp (blocked b hb)
  have amod : xs.sum % q = a := by
    rw [erase_sum ha, Nat.add_mod, da, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ra.2]
  have bmod : xs.sum % q = b := by
    rw [erase_sum hb, Nat.add_mod, db, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt rb.2]
  exact amod.symm.trans bmod

private theorem constant_list {xs : List Nat} {a : Nat} (h : ∀ b ∈ xs, b = a) :
    xs = List.replicate xs.length a := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have head : b = a := h b (by simp)
    have tail := ih fun b hb => h b (by simp [hb])
    rw [List.length_cons, List.replicate_succ, ← tail, head]

private theorem greedy_or_heavy {q : Nat} (positive : 0 < q) {xs : List Nat}
    (residue : ∀ a ∈ xs, 0 < a ∧ a < q) :
    (∃ ys, ys.Perm xs ∧ SuffixSafe q ys) ∨
      ∃ a d, a ∈ xs ∧ Order q a d ∧ d < xs.count a := by
  generalize hn : xs.length = n
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    by_cases tiny : xs.length ≤ 1
    · exact Or.inl ⟨xs, List.Perm.refl _, fun k kp kl => False.elim (by omega)⟩
    · by_cases available : ∃ a ∈ xs, ¬ q ∣ (xs.erase a).sum
      · obtain ⟨a, ha, safe⟩ := available
        have size := List.length_erase_of_mem ha
        have below : ∀ b ∈ xs.erase a, 0 < b ∧ b < q :=
          fun b hb => residue b (List.mem_of_mem_erase hb)
        rcases ih (xs.erase a).length (by omega) below rfl with ⟨ys, perm, tail⟩ | ⟨b, d, hb, ord, many⟩
        · left
          refine ⟨a :: ys, (perm.cons a).trans (List.perm_cons_erase ha).symm, ?_⟩
          intro k kp kl
          cases k with
          | zero => omega
          | succ k =>
            change ¬ q ∣ (ys.drop k).sum
            cases k with
            | zero => simpa [sum_perm perm] using safe
            | succ k => exact tail (k + 1) (by omega) (by simp at kl; omega)
        · right
          have grows : (xs.erase a).count b ≤ xs.count b :=
            List.Sublist.count_le b (List.erase_sublist (a := a) (l := xs))
          exact ⟨b, d, List.mem_of_mem_erase hb, ord, by omega⟩
      · right
        have blocked : ∀ a ∈ xs, q ∣ (xs.erase a).sum := by
          intro a ha
          exact Classical.byContradiction fun h => available ⟨a, ha, h⟩
        cases xs with
        | nil => simp at tiny
        | cons a rest =>
          have ha : a ∈ a :: rest := by simp
          have repeated : a :: rest = List.replicate (a :: rest).length a :=
            constant_list fun b hb => constant_of_blocked residue blocked hb ha
          have tailConst : rest = List.replicate rest.length a := by
            exact List.cons.inj repeated |>.2
          have div : q ∣ rest.length * a := by
            have pile := blocked a ha
            rw [List.erase_cons_head] at pile
            conv at pile => rhs; rw [tailConst]
            rw [List.sum_replicate_nat] at pile
            simpa [← congrArg List.length tailConst] using pile
          obtain ⟨d, ord⟩ := order_exists q a positive
          have enough : d ≤ rest.length := by
            by_cases less : rest.length < d
            · have nonempty : 0 < rest.length := by
                change ¬ rest.length + 1 ≤ 1 at tiny
                omega
              exact False.elim (ord.2.2 rest.length nonempty less div)
            · omega
          have count : List.count a (a :: rest) = (a :: rest).length := by
            apply List.count_eq_length.mpr
            exact fun b hb => constant_of_blocked residue blocked ha hb
          exact ⟨a, d, ha, ord, by simp [count]; omega⟩

private theorem at_most_one {q a d b i j : Nat} (ord : Order q a d)
    (ip : 0 < i) (il : i < d) (jp : 0 < j) (jl : j < d)
    (hi : q ∣ i * a + b) (hj : q ∣ j * a + b) : i = j := by
  have forbidden : ∀ x y, 0 < x → y < d → x < y →
      q ∣ x * a + b → q ∣ y * a + b → False := by
    intro x y xp yl xy dx dy
    have div := Nat.dvd_sub dy dx
    rw [Nat.add_sub_add_right, ← Nat.sub_mul] at div
    exact ord.2.2 (y - x) (by omega) (by omega) div
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (forbidden i j ip jl lt hi hj)
  · exact eq
  · exact False.elim (forbidden j i jp il gt hj hi)

private theorem avoid_offsets {q a d : Nat} (ord : Order q a d)
    {choices offsets : List Nat} (nodup : choices.Nodup)
    (range : ∀ i ∈ choices, 0 < i ∧ i < d) (enough : offsets.length < choices.length) :
    ∃ i ∈ choices, ∀ b ∈ offsets, ¬ q ∣ i * a + b := by
  induction offsets generalizing choices with
  | nil =>
    cases choices with
    | nil => simp at enough
    | cons i rest => exact ⟨i, by simp, by simp⟩
  | cons b rest ih =>
    by_cases existsBad : ∃ i ∈ choices, q ∣ i * a + b
    · obtain ⟨i, mem, bad⟩ := existsBad
      have le := List.length_erase_of_mem mem
      obtain ⟨j, inErase, safe⟩ := ih (choices := choices.erase i) (nodup.sublist List.erase_sublist)
        (fun i hi => range i (List.mem_of_mem_erase hi)) (by simp at enough; omega)
      obtain ⟨ne, inChoices⟩ := nodup.mem_erase_iff.mp inErase
      refine ⟨j, inChoices, ?_⟩
      intro c hc hcDiv
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ne (at_most_one ord (range j inChoices).1 (range j inChoices).2
          (range i mem).1 (range i mem).2 hcDiv bad)
      · exact safe c hc hcDiv
    · obtain ⟨j, mem, safe⟩ := ih nodup range (by simp at enough; omega)
      refine ⟨j, mem, ?_⟩
      intro c hc hcDiv
      rcases List.mem_cons.mp hc with rfl | hc
      · exact existsBad ⟨j, mem, hcDiv⟩
      · exact safe c hc hcDiv

private theorem extract_repeats (xs : List Nat) (a : Nat) :
    ∃ mid, (List.replicate (xs.count a) a ++ mid).Perm xs := by
  let equal := xs.filter (fun x => x == a)
  let rest := xs.filter (fun x => !(x == a))
  have perm : (equal ++ rest).Perm xs := List.filter_append_perm _ _
  have constant : ∀ b ∈ equal, b = a := by
    intro b hb
    exact beq_iff_eq.mp (List.mem_filter.mp hb).2
  have len : equal.length = xs.count a := by
    unfold equal List.count
    simp only [List.countP_eq_length_filter]
  rw [constant_list constant, len] at perm
  exact ⟨rest, perm⟩

private theorem repeat_split (a m j : Nat) (mid : List Nat) (bound : j ≤ m) :
    ((List.replicate j a ++ mid) ++ List.replicate (m - j) a).Perm
      (List.replicate m a ++ mid) := by
  have reorder : (mid ++ List.replicate (m - j) a).Perm (List.replicate (m - j) a ++ mid) :=
    List.perm_append_comm
  have split : List.replicate j a ++ List.replicate (m - j) a = List.replicate m a := by
    rw [List.replicate_append_replicate, show j + (m - j) = m by omega]
  simpa only [List.append_assoc, split] using
    (show ((List.replicate j a ++ mid) ++ List.replicate (m - j) a).Perm
          ((List.replicate j a ++ List.replicate (m - j) a) ++ mid) by
      simpa only [List.append_assoc] using reorder.append_left (List.replicate j a))

private theorem heavy_reorder {q a d m : Nat} {mid : List Nat} (ord : Order q a d)
    (many : d < m) (short : m + mid.length < 2 * d)
    (total : q ∣ (List.replicate m a ++ mid).sum) :
    ∃ ys, ys.Perm (List.replicate m a ++ mid) ∧ PrefixSafe q ys := by
  have nonempty : 0 < mid.length := by
    cases mid with
    | cons => simp
    | nil =>
      simp only [List.append_nil, List.sum_replicate_nat] at total
      have div := Nat.dvd_sub total ord.2.1
      rw [← Nat.sub_mul] at div
      exact False.elim (ord.2.2 (m - d) (by omega) (by simp at short; omega) div)
  let base := m - d + 1
  let candidates := List.range' base (d - base)
  let offsets := (List.range' 1 (mid.length - 1)).map (fun i => (mid.take i).sum)
  have range : ∀ i ∈ candidates, base ≤ i ∧ i < d := by
    intro i hi
    obtain ⟨k, hk, eq⟩ := List.mem_range'.mp hi
    simp only [Nat.one_mul] at eq
    omega
  have enough : offsets.length < candidates.length := by
    simp only [candidates, offsets, List.length_map, List.length_range', base]
    omega
  obtain ⟨j, inRange, safe⟩ := avoid_offsets ord List.nodup_range'
    (fun i hi => ⟨by have z := (range i hi).1; dsimp [base] at z; omega, (range i hi).2⟩) enough
  obtain ⟨jmin, jmax⟩ := range j inRange
  dsimp [base] at jmin
  let head := List.replicate j a
  let tail := List.replicate (m - j) a
  let ys := (head ++ mid) ++ tail
  have perm : ys.Perm (List.replicate m a ++ mid) := repeat_split a m j mid (by omega)
  have totalYs : q ∣ ys.sum := by rw [sum_perm perm]; exact total
  refine ⟨ys, perm, ?_⟩
  intro k kp kl bad
  by_cases first : k ≤ j
  · have headEq : ys.take k = List.replicate k a := by
      have hbound : k ≤ (head ++ mid).length := by simp [head]; omega
      have headBound : k ≤ head.length := by simpa [head] using first
      simp only [ys, List.take_append_of_le_length hbound, List.take_append_of_le_length headBound,
        head, List.take_replicate, Nat.min_eq_left first]
    rw [headEq, List.sum_replicate_nat] at bad
    exact ord.2.2 k kp (by omega) bad
  · by_cases last : j + mid.length ≤ k
    · have dropEq : ys.drop k = List.replicate (m + mid.length - k) a := by
        have split : k = (head ++ mid).length + (k - (j + mid.length)) := by
          simp only [List.length_append, head, List.length_replicate]
          omega
        have count : m - j - (k - (j + mid.length)) = m + mid.length - k := by omega
        calc
          ys.drop k = ys.drop ((head ++ mid).length + (k - (j + mid.length))) :=
            congrArg (fun i => ys.drop i) split
          _ = List.replicate (m + mid.length - k) a := by
            simp only [ys, List.drop_append, tail, List.drop_replicate, count]
      have remaining : 0 < m + mid.length - k := by
        simp only [ys, head, tail, List.length_append, List.length_replicate] at kl
        omega
      have below : m + mid.length - k < d := by omega
      have div := Nat.dvd_sub totalYs bad
      have eq : ys.sum - (ys.take k).sum = (ys.drop k).sum := by
        have split := sum_split ys k
        omega
      rw [eq, dropEq, List.sum_replicate_nat] at div
      exact ord.2.2 _ remaining below div
    · have headEq : ys.take k = head ++ mid.take (k - j) := by
        have hbound : k ≤ (head ++ mid).length := by simp [head]; omega
        rw [show ys = (head ++ mid) ++ tail by rfl, List.take_append_of_le_length hbound,
          List.take_append_eq_append_take]
        have bound : head.length ≤ k := by simp [head]; omega
        rw [List.take_of_length_le bound]
        simp only [head, List.length_replicate]
      have member : (mid.take (k - j)).sum ∈ offsets := by
        apply List.mem_map.mpr
        refine ⟨k - j, List.mem_range'.mpr ⟨k - j - 1, by omega, by omega⟩, rfl⟩
      rw [headEq, sum_append, show head.sum = j * a by simp [head]] at bad
      exact safe _ member bad

/-- Every short zero-sum multiset of nonzero residues admits an ordering
with no proper nonempty zero-sum prefix. -/
theorem reorder {q p : Nat} (positive : 0 < q)
    (minOrder : ∀ a d, 0 < a → a < q → Order q a d → p ≤ d)
    {xs : List Nat} (residue : ∀ a ∈ xs, 0 < a ∧ a < q)
    (short : xs.length < 2 * p) (total : q ∣ xs.sum) :
    ∃ ys, ys.Perm xs ∧ PrefixSafe q ys := by
  rcases greedy_or_heavy positive residue with ⟨ys, perm, safe⟩ | ⟨a, d, mem, order, many⟩
  · refine ⟨ys, perm, prefix_of_suffix ?_ safe⟩
    rwa [sum_perm perm]
  · have lb := minOrder a d (residue a mem).1 (residue a mem).2 order
    obtain ⟨mid, perm⟩ := extract_repeats xs a
    have len := perm.length_eq
    simp only [List.length_append, List.length_replicate] at len
    obtain ⟨ys, reordered, safe⟩ := heavy_reorder (mid := mid) order many (by omega)
      (by rwa [sum_perm perm])
    exact ⟨ys, reordered.trans perm, safe⟩

def LeastDivisor (q p : Nat) : Prop := 1 < p ∧ p ∣ q ∧ ∀ k, 1 < k → k ∣ q → p ≤ k

theorem order_dvd_modulus {q a d : Nat} (ord : Order q a d) : d ∣ q := by
  have decomp : q % d * a + (q / d) * (d * a) = q * a := by
    rw [← Nat.mul_assoc, Nat.mul_comm (q / d) d, ← Nat.add_mul, Nat.mod_add_div]
  have div := Nat.dvd_sub (show q ∣ q * a from ⟨a, rfl⟩)
    (Nat.dvd_mul_left_of_dvd ord.2.1 (q / d))
  rw [← decomp, Nat.add_sub_cancel] at div
  by_cases zero : q % d = 0
  · exact Nat.dvd_of_mod_eq_zero zero
  · have lt := Nat.mod_lt q ord.1
    exact False.elim (ord.2.2 (q % d) (Nat.pos_of_ne_zero zero) lt div)

theorem reorder_below_twice_least_divisor {q p : Nat} (hp : LeastDivisor q p)
    (qpos : 0 < q) {xs : List Nat} (residue : ∀ a ∈ xs, 0 < a ∧ a < q)
    (short : xs.length < 2 * p) (total : q ∣ xs.sum) :
    ∃ ys, ys.Perm xs ∧ PrefixSafe q ys := by
  refine reorder qpos ?_ residue short total
  intro a d ap al ord
  apply hp.2.2 d _ (order_dvd_modulus ord)
  by_cases more : 1 < d
  · exact more
  · have eq : d = 1 := by have z := ord.1; omega
    have div := ord.2.1
    rw [eq, Nat.one_mul, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt al] at div
    omega

theorem obstruction_at_twice_least_divisor {q p : Nat} (hp : LeastDivisor q p)
    (qpos : 0 < q) :
    ∃ xs : List Nat, xs.length = 2 * p ∧ (∀ a ∈ xs, 0 < a ∧ a < q) ∧
      q ∣ xs.sum ∧ ∀ ys, ys.Perm xs → ¬ PrefixSafe q ys := by
  obtain ⟨a, eq⟩ := hp.2.1
  have aPos : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro zero
    simp [zero] at eq
    omega
  have plt : 1 < p := hp.1
  have alt : a < q := by
    rw [eq, ← Nat.one_mul (n := a)]
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right plt aPos
  let xs := List.replicate (2 * p) a
  have mid : q ∣ p * a := by rw [← eq]; exact Nat.dvd_refl q
  refine ⟨xs, List.length_replicate, ?_, ?_, ?_⟩
  · intro b hb
    have same := (List.mem_replicate.mp hb).2
    cases same
    exact ⟨aPos, alt⟩
  · simpa only [xs, List.sum_replicate_nat, Nat.mul_assoc] using Nat.dvd_mul_left_of_dvd mid 2
  · intro ys perm safe
    have same : ys = List.replicate (2 * p) a := by
      have const : ∀ b ∈ ys, b = a := by
        intro b hb
        have inXs : b ∈ xs := perm.mem_iff.mp hb
        exact (List.mem_replicate.mp inXs).2
      have len : ys.length = 2 * p := perm.length_eq.trans List.length_replicate
      rw [constant_list const, len]
    have danger : ¬ q ∣ (ys.take p).sum := safe p (by omega) (by simp [same]; omega)
    exact danger (by simpa [same, Nat.min_eq_left (show p ≤ 2 * p by omega)] using mid)

structure Change (q : Nat) where
  src : Fin q
  dst : Fin q
  different : src ≠ dst
  deriving DecidableEq

def Change.increment {q : Nat} (c : Change q) : Nat :=
  if c.src.val ≤ c.dst.val then c.dst.val - c.src.val else q + c.dst.val - c.src.val

private theorem Change.increment_range {q : Nat} (c : Change q) :
    0 < c.increment ∧ c.increment < q := by
  have ne : c.src.val ≠ c.dst.val := fun h => c.different (Fin.ext h)
  have hs := c.src.isLt
  have ht := c.dst.isLt
  unfold Change.increment
  split <;> omega

private theorem Change.step_mod {q : Nat} (c : Change q) :
    (c.src.val + c.increment) % q = c.dst.val % q := by
  unfold Change.increment
  split
  · rename_i le
    rw [show c.src.val + (c.dst.val - c.src.val) = c.dst.val by omega]
  · rename_i gt
    have hs := c.src.isLt
    rw [show c.src.val + (q + c.dst.val - c.src.val) = c.dst.val + q by omega]
    simp [Nat.add_mod]

private theorem map_perm_lift {α β : Type} [DecidableEq α]
    (f : α → β) {xs : List α} {values : List β} (h : values.Perm (xs.map f)) :
    ∃ ys : List α, ys.Perm xs ∧ ys.map f = values := by
  induction values generalizing xs with
  | nil =>
    have len := h.length_eq
    simp at len
    have zero : xs.length = 0 := by omega
    cases xs with
    | nil => exact ⟨[], List.Perm.nil, rfl⟩
    | cons => simp at zero
  | cons first rest ih =>
    have mem : first ∈ xs.map f := h.mem_iff.mp (by simp)
    obtain ⟨c, hc, eq⟩ := List.mem_map.mp mem
    subst first
    have perm := List.perm_cons_erase hc
    have m := perm.map f
    change (xs.map f).Perm (f c :: (xs.erase c).map f) at m
    obtain ⟨ys, p, rfl⟩ := ih (h.trans m).cons_inv
    exact ⟨c :: ys, (p.cons c).trans perm.symm, rfl⟩

private theorem sum_mod_change {q : Nat} (xs : List (Change q)) :
    ((xs.map (fun c => c.src.val)).sum + (xs.map Change.increment).sum) % q =
      (xs.map (fun c => c.dst.val)).sum % q := by
  induction xs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have regroup : c.src.val + (cs.map (fun c => c.src.val)).sum +
        (c.increment + (cs.map Change.increment).sum) =
        (c.src.val + c.increment) + ((cs.map (fun c => c.src.val)).sum +
          (cs.map Change.increment).sum) := by omega
    rw [regroup, Nat.add_mod, c.step_mod, ih, ← Nat.add_mod]

private theorem cancel_color {q x n : Nat} (qpos : 0 < q)
    (eq : (x + n) % q = x % q) : q ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have xl := Nat.mod_lt x qpos
  have nl := Nat.mod_lt n qpos
  rw [Nat.add_mod] at eq
  by_cases low : x % q + n % q < q
  · rw [Nat.mod_eq_of_lt low] at eq
    omega
  · have z : x % q + n % q = (x % q + n % q - q) + q := by omega
    have lt : x % q + n % q - q < q := by omega
    have shift : (x % q + n % q) % q = x % q + n % q - q := by
      calc
        _ = ((x % q + n % q - q) + q) % q := congrArg (· % q) z
        _ = _ := by simp [Nat.add_mod, Nat.mod_eq_of_lt lt]
    rw [shift] at eq
    omega

/-- `changes` lists just the differing coordinates. A permutation of these
coordinates is a geodesic schedule. At each proper nonempty stage the sum color
differs from the starting color, including an arbitrary unchanged contribution. -/
theorem hamming_schedule {q p : Nat} (hp : LeastDivisor q p) (qpos : 0 < q)
    (changes : List (Change q)) (short : changes.length < 2 * p)
    (same : (changes.map (fun c => c.src.val)).sum % q =
      (changes.map (fun c => c.dst.val)).sum % q) :
    ∃ plan : List (Change q), plan.Perm changes ∧ ∀ fixed k, 0 < k → k < plan.length →
      (fixed + (changes.map (fun c => c.src.val)).sum +
        ((plan.take k).map Change.increment).sum) % q ≠
        (fixed + (changes.map (fun c => c.src.val)).sum) % q := by
  have zero := cancel_color qpos ((sum_mod_change changes).trans same.symm)
  have bounded : ∀ a ∈ changes.map Change.increment, 0 < a ∧ a < q := by
    intro a ha
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
    exact c.increment_range
  obtain ⟨values, perm, safe⟩ := reorder_below_twice_least_divisor hp qpos bounded
    (by simpa using short) zero
  obtain ⟨plan, move, eq⟩ := map_perm_lift Change.increment perm
  refine ⟨plan, move, ?_⟩
  intro fixed k kp kl bad
  have div := cancel_color qpos bad
  have len : values.length = plan.length := by rw [← eq, List.length_map]
  apply safe k kp (by omega)
  rwa [← eq, ← List.map_take]

end ZeroSumOrdering

#print axioms ZeroSumOrdering.hamming_schedule
#print axioms ZeroSumOrdering.obstruction_at_twice_least_divisor
