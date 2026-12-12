import Std

namespace TreeFans

variable {V I : Type}

/-- Every vertex on the route has the same label. Its endpoint is outside C. -/
inductive Escape (E : V → V → Prop) (C : V → Prop) (tag : V → I → Prop)
    (i : I) : V → Prop
  | out {x} : tag x i → ¬ C x → Escape E C tag i x
  | prepend {x y} : tag x i → E x y → Escape E C tag i y → Escape E C tag i x

/-- The closure property of a component after deletion. -/
def ClosedOff (E : V → V → Prop) (C : V → Prop) (cut : List V) : Prop :=
  ∀ x y, C x → E x y → y ∉ cut → C y

variable {E : V → V → Prop} {C : V → Prop} {cut : List V} {tag : V → I → Prop}

theorem route_hit {i : I} {y : V} (closed : ClosedOff E C cut)
    (route : Escape E C tag i y) :
    ∀ x, C x → E x y → ∃ z ∈ cut, tag z i := by
  induction route with
  | @out y hy outside =>
    intro x hx edge
    exact ⟨y, Classical.byContradiction (fun h => outside (closed x y hx edge h)), hy⟩
  | @prepend y z hy edge _ ih =>
    intro x hx step
    by_cases h : y ∈ cut
    · exact ⟨y,h,hy⟩
    · exact ih y (closed x y hx step h) edge

theorem count_hits [DecidableEq V] {ids : List I} (distinct : ids.Nodup)
    (unique : ∀ z i j, tag z i → tag z j → i = j)
    (hits : ∀ i ∈ ids, ∃ z ∈ cut, tag z i) : ids.length ≤ cut.length := by
  induction ids generalizing cut with
  | nil => simp
  | cons i ids ih =>
    obtain ⟨z,hz,hi⟩ := hits i (by simp)
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    have smaller : ∀ j ∈ ids, ∃ w ∈ cut.erase z, tag w j := by
      intro j hj
      obtain ⟨w,hw,label⟩ := hits j (by simp [hj])
      have ne : w ≠ z := by
        intro eq
        subst w
        exact fresh ((unique z j i label hi) ▸ hj)
      exact ⟨w,(List.mem_erase_of_ne ne).mpr hw,label⟩
    have bound := ih tail smaller
    rw [List.length_erase_of_mem hz] at bound
    have positive := List.length_pos_of_mem hz
    simp only [List.length_cons]
    omega

/-- Apply this at a configuration of maximum cardinality in a separated
component, using one label per neighbour. -/
theorem fan_bound [DecidableEq V] {ids : List I} {x : V}
    (closed : ClosedOff E C cut) (inside : C x) (distinct : ids.Nodup)
    (unique : ∀ z i j, tag z i → tag z j → i = j)
    (fan : ∀ i ∈ ids, ∃ y, E x y ∧ Escape E C tag i y) :
    ids.length ≤ cut.length := by
  apply count_hits distinct unique
  intro i hi
  obtain ⟨y,edge,route⟩ := fan i hi
  exact route_hit closed route x inside edge

/-- The singleton core connects via an empty set, the direct pair,
and one path through each other singleton. -/
theorem core_connects [DecidableEq V] {ids : List I} {x y : V}
    (closed : ClosedOff E C cut) (inside : C x) (survives : y ∉ cut)
    (distinct : ids.Nodup) (few : cut.length < ids.length)
    (unique : ∀ z i j, tag z i → tag z j → i = j)
    (paths : ∀ i ∈ ids,
      (∃ a, tag a i ∧ E x a ∧ E a y) ∨
      (∃ a b d, tag a i ∧ tag b i ∧ tag d i ∧ E x a ∧ E a b ∧ E b d ∧ E d y)) :
    C y := by
  apply Classical.byContradiction
  intro out
  apply Nat.not_le_of_gt few
  apply count_hits distinct unique
  intro i hi
  by_cases h : ∃ z ∈ cut, tag z i
  · exact h
  have clear : ∀ z, tag z i → z ∉ cut := fun z hz hc => h ⟨z,hc,hz⟩
  exfalso
  apply out
  rcases paths i hi with ⟨a,ha,e,f⟩ | ⟨a,b,d,ha,hb,hd,e,f,g,k⟩
  · exact closed a y (closed x a inside e (clear a ha)) f survives
  · have ca := closed x a inside e (clear a ha)
    have cb := closed a b ca f (clear b hb)
    exact closed d y (closed b d cb g (clear d hd)) k survives

/-- Cyclic interval of length k starting at i. -/
def gap (n i j : Nat) := if i ≤ j then j - i else n + j - i
def prev (n j : Nat) := if j = 0 then n - 1 else j - 1

theorem interval_unique {n i j k l : Nat} (hi : i < n) (hj : j < n)
    (hk : 0 < k ∧ k < n) (hl : 0 < l ∧ l < n)
    (same : ∀ z < n, gap n i z < k ↔ gap n j z < l) : i = j := by
  have hp : prev n i < n := by unfold prev; split <;> omega
  have start := (same i hi).mp (by simp [gap, hk.1])
  have before := (same (prev n i) hp).mpr
  unfold gap prev at *
  repeat' first | split at start | split at before | omega

/-- Removing the first vertex shortens a cyclic interval and advances its start. -/
theorem shorten {n i j k : Nat} (hi : i < n) (hj : j < n)
    (hk : 0 < k ∧ k ≤ n) :
    gap n i j < k ∧ j ≠ i ↔ gap n (if i+1=n then 0 else i+1) j < k-1 := by
  unfold gap
  repeat' first | split | omega

/-- If u and v are two neighbours of x, the unique path from u to v
uses x. A third token w cannot be in both of their branches at x. -/
theorem no_double_slide {B : Type} (branch : V → B) (u v w : V)
    (diff : branch u ≠ branch v)
    (slideU : branch v = branch w) (slideV : branch u = branch w) : False :=
  diff (slideV.trans slideU.symm)

/-- In a two-token component, an internal slide into a common neighbour
would create a pair at distance one from a pair at distance two. -/
theorem pair_choice {d : Nat} (chosen : d ≤ 1) (common : d = 2) : False := by omega

/-- Hull arithmetic. The interior contributes one term d(v)-2, and
each end contributes d(v)-1. The first equation is the handshake identity. -/
theorem hull_count (ends interiorExcess branches outward inward deep : Nat)
    (handshake : branches + ends = interiorExcess + 2) :
    ends + branches + outward + inward + deep =
      2 + interiorExcess + outward + inward + deep := by omega

theorem nonstar_hull (w da db extra inward deep : Nat)
    (endPos : 1 ≤ da) (insideDeg : 2 ≤ db) (weight : w ≤ da + db)
    (slack : 0 < extra + inward + deep) :
    w ≤ 2 + (db - 2) + (da - 1) + extra + inward + deep := by omega

theorem star_hull (w center minimumEnd outward deep : Nat)
    (edge : w ≤ center + minimumEnd) (positive : 0 < minimumEnd)
    (twoEnds : 2 * (minimumEnd - 1) ≤ outward)
    (notHostStar : 0 < outward + deep) :
    w ≤ center + outward + deep := by omega

theorem adjacent_pair (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    2 + (a-1) + (b-1) = a+b := by omega

end TreeFans
