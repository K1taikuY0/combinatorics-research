import Std

namespace BalancedUpper

/-- Cost of a merge tree with each cup recorded by its starting vertex.
The list of vertices is ordered by the traversal of the merge tree. -/
inductive Gather : List Nat → Nat → Nat → Prop
  | one (x : Nat) : Gather [x] x 0
  | merge {left right : List Nat} {u v p q : Nat} :
      Gather left u p → Gather right v q →
      (u + left.length = v ∨ v + left.length = u) →
      Gather (left ++ right) v (p + q + left.length)

private theorem Gather.translate {xs : List Nat} {r c : Nat} (h : Gather xs r c) (a : Nat) :
    Gather (xs.map (a + ·)) (a + r) c := by
  induction h with
  | one => exact .one _
  | merge _ _ jump send receive =>
    rw [List.map_append, ← List.length_map (f := fun x => a+x)]
    refine .merge send receive ?_
    simp only [List.length_map]
    rcases jump with forward | backward
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

private theorem Gather.reflect {xs : List Nat} {r c : Nat}
    (h : Gather xs r c) {a : Nat} (valid : ∀ x ∈ xs, x ≤ a) :
    Gather (xs.map (a - ·)) (a - r) c := by
  have root_mem {xs : List Nat} {r c : Nat} (h : Gather xs r c) : r ∈ xs := by
    induction h with
    | one => simp
    | merge _ _ _ _ hr => exact List.mem_append_right _ hr
  induction h with
  | one => exact .one _
  | @merge xs ys u v p q hl hr jump ihl ihr =>
    have fitsL : ∀ x ∈ xs, x ≤ a := fun x hx => valid x (List.mem_append_left _ hx)
    have fitsR : ∀ x ∈ ys, x ≤ a := fun x hx => valid x (List.mem_append_right _ hx)
    have uBound := fitsL u (root_mem hl)
    have vBound := fitsR v (root_mem hr)
    rw [List.map_append, ← List.length_map (f := fun x => a-x)]
    refine .merge (ihl fitsL) (ihr fitsR) ?_
    simp only [List.length_map]
    rcases jump with forward | backward
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

private theorem range'_shift (a b n : Nat) :
    (List.range' b n).map (a + ·) = List.range' (a+b) n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons, ih, Nat.add_assoc]

private theorem range'_zero (n : Nat) : List.range' 0 n = List.range n := by
  rw [List.range_eq_range']

private theorem range_shift (a n : Nat) :
    (List.range n).map (a + ·) = List.range' a n := by
  rw [← range'_zero, range'_shift, Nat.add_zero]

private theorem nodup_map_on {xs : List Nat} (unique : xs.Nodup) (f : Nat → Nat)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih tail (fun x hx y hy => inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hit
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp hit
    have same := inj j (List.mem_cons_of_mem _ hj) x (by simp) eq
    exact fresh (same ▸ hj)

private theorem count_one {xs : List Nat} (unique : xs.Nodup) {a : Nat} (mem : a ∈ xs) :
    xs.count a = 1 := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | hx
    · simp [List.count_eq_zero_of_not_mem fresh]
    · have ne : a ≠ x := fun eq => fresh (eq ▸ hx)
      simp [List.count_cons, ne, Ne.symm ne, ih rest hx]

private theorem reflect_range {n : Nat} :
    ((List.range n).map (n - 1 - ·)).Perm (List.range n) := by
  have maps : ∀ i ∈ List.range n, n - 1 - i < n := by
    intro i hi
    have lt := List.mem_range.mp hi
    omega
  have mappedNodup : ((List.range n).map (n - 1 - ·)).Nodup := by
    apply nodup_map_on List.nodup_range
    intro x hx y hy eq
    have xlt := List.mem_range.mp hx
    have ylt := List.mem_range.mp hy
    omega
  apply List.perm_iff_count.mpr
  intro z
  have iffMem : z ∈ (List.range n).map (n - 1 - ·) ↔ z ∈ List.range n := by
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro hz
      exact ⟨n-1-z, by omega, by omega⟩
  by_cases hm : z ∈ List.range n
  · rw [count_one mappedNodup (iffMem.mpr hm), count_one List.nodup_range hm]
  · rw [List.count_eq_zero_of_not_mem (fun h => hm (iffMem.mp h)), List.count_eq_zero_of_not_mem hm]

private theorem balanced_split {n r b : Nat} (size : 2 ≤ n) (power : n ≤ 2^(b+1))
    (long : r ≤ n-1-r) :
    ∃ m, 0 < m ∧ m < n ∧ r < n-m ∧ n-m ≤ r+m ∧ r+m < n ∧
      m ≤ 2^b ∧ n-m ≤ 2^b ∧ 2*m ≤ n+1 := by
  let m := if r = 0 then (n+1)/2 else n/2
  have hpow : n ≤ 2^b * 2 := by simpa only [Nat.pow_succ] using power
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [m] <;> split <;> omega

/-- If n fits in b binary levels, there is an exact legal merge tree of
cost at most (b*n+n-1)/2 at every target. The previous section's weights
refer to the size of the sending pile, including the last move. -/
theorem balanced {n r b : Nat} (rn : r < n) (power : n ≤ 2^b) :
    ∃ xs c, xs.Perm (List.range n) ∧ Gather xs r c ∧ 2*c+1 ≤ b*n+n := by
  induction b generalizing n r with
  | zero =>
    have nOne : n = 1 := by simp at power; omega
    have rZero : r = 0 := by omega
    subst n
    subst r
    exact ⟨[0],0,by decide,.one 0,by decide⟩
  | succ b ih =>
    by_cases small : n = 1
    · subst n
      have rZero : r = 0 := by omega
      subst r
      exact ⟨[0],0,by decide,.one 0,by omega⟩
    have right_long {t : Nat} (tn : t < n) (long : t ≤ n-1-t) :
        ∃ xs c, xs.Perm (List.range n) ∧ Gather xs t c ∧ 2*c+1 ≤ (b+1)*n+n := by
      obtain ⟨m, mp, mn, tLeft, origin, endlt, mPow, prefixPow, nearHalf⟩ :=
        balanced_split (by omega) power long
      let firstLen := n-m
      let x := t+m-firstLen
      have xlt : x < m := by dsimp [x,firstLen]; omega
      obtain ⟨xs, p, ph, px, costP⟩ := ih xlt mPow
      obtain ⟨ys, q, qh, qy, costQ⟩ := ih tLeft prefixPow
      have len : xs.length = m := by simpa using ph.length_eq
      have offset : firstLen+x = t+m := by dsimp [x,firstLen]; omega
      let send := xs.map (firstLen + ·)
      have launch : Gather send (t+m) p := by simpa only [offset] using px.translate firstLen
      have sendLen : send.length = m := by simp [send,len]
      have sendBlock : send.Perm (List.range' firstLen m) := by
        simpa only [send, range_shift] using ph.map (firstLen + ·)
      have cover : (send ++ ys).Perm (List.range n) := by
        have perm := List.perm_append_comm.trans (qh.append sendBlock)
        have identity : List.range firstLen ++ List.range' firstLen m = List.range n := by
          calc
            List.range firstLen ++ List.range' firstLen m = List.range' 0 (firstLen+m) := by
              simpa only [range'_zero, Nat.zero_add] using
                (List.range'_append_1 (s := 0) (m := firstLen) (n := m))
            _ = List.range n := by rw [show firstLen+m=n by dsimp [firstLen]; omega, range'_zero]
        exact identity ▸ perm
      have co : 2*(p+q+m)+1 ≤ (b+1)*n+n := by
        rw [Nat.add_mul, Nat.one_mul]
        have split : b*(n-m)+b*m = b*n := by rw [← Nat.mul_add, show n-m+m=n by omega]
        omega
      have gathered := Gather.merge launch qy (Or.inr (by rw [sendLen]))
      rw [sendLen] at gathered
      exact ⟨send ++ ys,p+q+m,cover,gathered,co⟩
    by_cases long : r ≤ n-1-r
    · exact right_long rn long
    · let t := n-1-r
      have tn : t < n := by dsimp [t]; omega
      have flip : n-1-t = r := by dsimp [t]; omega
      obtain ⟨xs,c,perm,play,bound⟩ := right_long tn (by rw [flip]; dsimp [t]; omega)
      have supports : ∀ x ∈ xs, x ≤ n-1 := by
        intro x hx
        have lt := List.mem_range.mp (perm.mem_iff.mp hx)
        omega
      exact ⟨xs.map (n-1-·), c, (perm.map _).trans reflect_range, by rw [← flip]; exact play.reflect supports, bound⟩

end BalancedUpper

#print axioms BalancedUpper.balanced
