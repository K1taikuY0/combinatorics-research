import BalancedUpper
import ExactDP
import LowerBound

namespace PathTransport

open ExactCupCost PathCupTransport.Lower

private theorem gather_build {s : List Nat} {t c : Nat} (h : BalancedUpper.Gather s t c) :
    Build distance s t c := by
  induction h with
  | one => exact .single _
  | merge _ _ jump ih₁ ih₂ =>
    exact .join ih₁ ih₂ (by unfold distance; rcases jump with next | next <;> omega)

private theorem potential_append (xs ys : List Nat) (t : Nat) :
    potential (xs ++ ys) t = potential xs t + potential ys t := by
  induction xs with
  | nil => simp [potential]
  | cons a xs ih => simp [potential] at ih ⊢; omega

private theorem tree_bound {s : List Nat} {t c : Nat} (h : Build distance s t c)
    (unique : s.Nodup) : potential s t ≤ 5*c := by
  induction h with
  | single x =>
    have zero : Nat.log2 1 = 0 := by simpa only [Nat.pow_zero] using (Nat.log2_two_pow (n := 0))
    simp [potential, level, distance, zero]
  | @join a b u v p q ta tb jump ihA ihB =>
    have uniqueA := unique.sublist (List.sublist_append_left a b)
    have uniqueB := unique.sublist (List.sublist_append_right a b)
    have pos := List.length_pos_of_mem ta.root_mem
    have gain := move_bound a uniqueA u v pos jump
    have aBound := ihA uniqueA
    have bBound := ihB uniqueB
    rw [potential_append]
    omega

theorem every_play_lower {n t c : Nat} (h : PlayCost distance (List.range n) t c) :
    n * Nat.log2 n ≤ 5*c+4*n := by
  obtain ⟨s, perm, tree⟩ := (tree_iff_play List.nodup_range).mpr h
  have unique := perm.symm.nodup List.nodup_range
  have final := target_bound s unique t
  have bound := tree_bound tree unique
  have len : s.length = n := by simpa using perm.length_eq
  rw [len] at final
  omega

theorem feasible_upper {n t b : Nat} (target : t < n) (h : n ≤ 2^b) :
    ∃ c, PlayCost distance (List.range n) t c ∧ 2*c+1 ≤ b*n+n := by
  obtain ⟨s,c,perm,gather,bound⟩ := BalancedUpper.balanced target h
  exact ⟨c,(tree_iff_play List.nodup_range).mp ⟨s,perm,gather_build gather⟩,bound⟩

def minimum (n target : Nat) : Option Nat :=
  (candidates distance n (List.range n) target).min?

theorem exact_and_bounded {n t b : Nat} (target : t < n) (h : n ≤ 2^b) :
    ∃ m, minimum n t = some m ∧ PlayCost distance (List.range n) t m ∧
      (∀ c, PlayCost distance (List.range n) t c → m ≤ c) ∧
      n * Nat.log2 n ≤ 5*m + 4*n ∧ 2*m+1 ≤ b*n+n := by
  obtain ⟨cost, achievable, upper⟩ := feasible_upper target h
  have valid := (exact_play_cost List.nodup_range).mpr achievable
  have eq := min_recurrence (d := distance) (fuel := n) (s := List.range n) (t := t)
  simp only [List.length_range] at valid
  have nonempty := List.isSome_min?_of_mem valid
  have someMin : (minimum n t).isSome = true := by
    unfold minimum
    rw [eq]
    exact nonempty
  cases mEq : minimum n t with
  | none => simp [mEq] at someMin
  | some m =>
    have certificate : (candidates distance (List.range n).length (List.range n) t).min? = some m := by
      simpa only [List.length_range] using mEq
    obtain ⟨plays, least⟩ := (minimum_play_cost List.nodup_range).mp certificate
    have dominates := least cost achievable
    exact ⟨m, rfl, plays, least, every_play_lower plays, by omega⟩

end PathTransport

#print axioms PathTransport.exact_and_bounded
