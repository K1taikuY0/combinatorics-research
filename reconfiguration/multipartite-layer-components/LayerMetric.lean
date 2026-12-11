import Std

namespace MultipartiteMetric

abbrev Holes := Nat → Bool

def change (s : Holes) (u v : Nat) : Holes := fun i =>
  if i = u then false else if i = v then true else s i

def tally (stat : Nat → Bool → Nat) (s : Holes) : Nat → Nat
  | 0 => 0
  | n+1 => tally stat s n + stat n (s n)

private theorem tally_below {stat : Nat → Bool → Nat} {s t : Holes} {n : Nat}
    (h : ∀ i, i < n → s i = t i) : tally stat s n = tally stat t n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tally,h n (by omega),ih (fun i hi => h i (by omega))]

private theorem tally_change {stat : Nat → Bool → Nat} {s : Holes} {u v n : Nat}
    (uBound : u < n) (vBound : v < n) (ne : u ≠ v) :
    tally stat (change s u v) n + stat u (s u) + stat v (s v) =
    tally stat s n + stat u false + stat v true := by
  have single (site : Nat) (val : Bool) (s : Holes) (n : Nat) (inside : site < n) :
      tally stat (fun i => if i = site then val else s i) n + stat site (s site) =
      tally stat s n + stat site val := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases top : n = site
      · subst n
        have same : tally stat (fun i => if i = site then val else s i) site = tally stat s site :=
          tally_below (fun _ hi => if_neg (Nat.ne_of_lt hi))
        change tally stat (fun i => if i = site then val else s i) site + stat site (if site = site then val else s site) + stat site (s site) = _
        simp [same, tally]
        omega
      · have bottom := ih (by omega)
        change tally stat (fun i => if i = site then val else s i) n + stat n (if n = site then val else s n) + stat site (s site) = _
        simp only [if_neg top, tally]
        omega
  let midway : Holes := fun i => if i = v then true else s i
  have first := single v true s n vBound
  have second := single u false midway n uBound
  have atU : midway u = s u := if_neg ne
  rw [atU] at second
  change tally stat midway n + stat v (s v) = _ at first
  change tally stat (change s u v) n + stat u (s u) =
    tally stat midway n + stat u false at second
  omega

def missing (target : Holes) (i : Nat) (present : Bool) : Nat :=
  if target i && !present then 1 else 0

def mismatch (part : Nat → Nat) (p : Nat) (target : Holes) (i : Nat) (present : Bool) : Nat :=
  if part i = p ∧ present ≠ target i then 1 else 0

def Legal (part : Nat → Nat) (n : Nat) (s : Holes) (u v : Nat) : Prop :=
  u < n ∧ v < n ∧ part u ≠ part v ∧ s u = true ∧ s v = false

inductive Journey (part : Nat → Nat) (n : Nat) (valid : Holes → Prop) : Holes → Holes → Nat → Prop
  | done (s : Holes) : Journey part n valid s s 0
  | step {s target : Holes} {u v count : Nat} : Legal part n s u v → valid (change s u v) →
      Journey part n valid (change s u v) target count → Journey part n valid s target (count+1)

private theorem missing_step {part : Nat → Nat} {n u v : Nat} {s target : Holes}
    (h : Legal part n s u v) : tally (missing target) s n ≤ tally (missing target) (change s u v) n + 1 := by
  obtain ⟨inU,inV,opposite,atU,atV⟩ := h
  have eq := tally_change (stat := missing target) (s := s) inU inV (fun e => opposite (congrArg part e))
  rw [atU,atV] at eq
  cases xu : target u <;> cases xv : target v <;> simp [missing,xu,xv] at eq <;> omega

private theorem mismatch_step {part : Nat → Nat} {n u v : Nat} {s target : Holes}
    (p : Nat) (h : Legal part n s u v) :
    tally (mismatch part p target) s n ≤ tally (mismatch part p target) (change s u v) n + 1 := by
  obtain ⟨inU,inV,opposite,atU,atV⟩ := h
  have eq := tally_change (stat := mismatch part p target) (s := s) inU inV (fun e => opposite (congrArg part e))
  rw [atU,atV] at eq
  by_cases nearU : part u = p <;> by_cases nearV : part v = p
  · exact False.elim (opposite (nearU.trans nearV.symm))
  · cases xu : target u <;> simp [mismatch,nearU,nearV,xu] at eq <;> omega
  · cases xv : target v <;> simp [mismatch,nearU,nearV,xv] at eq <;> omega
  · simp [mismatch,nearU,nearV] at eq; omega

private theorem telescope {stat : Nat → Bool → Nat} {n count : Nat} {part : Nat → Nat}
    {valid : Holes → Prop} {s t : Holes} (j : Journey part n valid s t count)
    (estimate : ∀ (s : Holes) u v, Legal part n s u v → tally stat s n ≤ tally stat (change s u v) n + 1) :
    tally stat s n ≤ tally stat t n + count := by
  induction j with
  | done => omega
  | step legal _ _ ih => have q := estimate _ _ _ legal; omega

private theorem tally_self (stat : Nat → Bool → Nat) (t : Holes)
    (h : ∀ i, stat i (t i) = 0) (n : Nat) : tally stat t n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tally,ih,h,Nat.add_zero]

/-- In any legal sequence the distance is at least the number of missing
target holes and the number of mismatched vertices in any single part. -/
theorem lower_bounds {n count : Nat} {part : Nat → Nat} {valid : Holes → Prop}
    {s t : Holes} (j : Journey part n valid s t count) :
    tally (missing t) s n ≤ count ∧ ∀ p, tally (mismatch part p t) s n ≤ count := by
  have a := telescope j (stat := missing t) (fun _ _ _ => missing_step)
  have az := tally_self (missing t) t (by intro i; cases h : t i <;> simp [missing,h]) n
  rw [az,Nat.zero_add] at a
  refine ⟨a,?_⟩
  intro p
  have b := telescope j (stat := mismatch part p t) (fun _ _ _ => mismatch_step p)
  have bz := tally_self (mismatch part p t) t (by intro i; simp [mismatch]) n
  rwa [bz,Nat.zero_add] at b

end MultipartiteMetric

#print axioms MultipartiteMetric.lower_bounds
