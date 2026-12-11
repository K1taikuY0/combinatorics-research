import Std

namespace MultipartiteJohnson

variable {V P : Type}

def Regular (part : V → P) (A : V → Prop) : Prop :=
  ∃ x y, A x ∧ A y ∧ part x ≠ part y

def Swap (A : V → Prop) (x y : V) : V → Prop :=
  fun z => (A z ∧ z ≠ x) ∨ z = y

def Slide (part : V → P) (A B : V → Prop) : Prop :=
  ∃ x y, A x ∧ ¬ A y ∧ part x ≠ part y ∧ B = Swap A x y

private theorem retains {A : V → Prop} {x y z : V} (a : A z) (ne : z ≠ x) :
    Swap A x y z := Or.inl ⟨a,ne⟩

private theorem inserted (A : V → Prop) (x y : V) : Swap A x y y := Or.inr rfl

private theorem regular_other {part : V → P} {A : V → Prop} (reg : Regular part A) (x : V) :
    ∃ z, A z ∧ z ≠ x := by
  classical
  obtain ⟨u,v,hu,hv,ne⟩ := reg
  by_cases eq : u = x
  · refine ⟨v,hv,?_⟩
    intro vv
    exact ne (congrArg part (eq.trans vv.symm))
  · exact ⟨u,hu,eq⟩

/-- Keep any prescribed surplus gap removal. If every first choice would
concentrate all gaps in one part, regularity of the target supplies a better
choice of deficit gap. -/
theorem regular_progress {part : V → P} {A B : V → Prop} {x y : V}
    (source : Regular part A) (target : Regular part B)
    (notTarget : ¬ B x) (deficit : B y) (notSource : ¬ A y) :
    ∃ y', B y' ∧ ¬ A y' ∧ Regular part (Swap A x y') := by
  classical
  by_cases works : Regular part (Swap A x y)
  · exact ⟨y,deficit,notSource,works⟩
  · have samePart (z : V) (old : A z) (ne : z ≠ x) : part z = part y := by
      exact Classical.byContradiction fun other => works ⟨z,y,retains old ne,inserted A x y,other⟩
    obtain ⟨u,v,hu,hv,apart⟩ := target
    have hasOther : ∃ w, B w ∧ part y ≠ part w := by
      by_cases eq : part y = part u
      · exact ⟨v,hv,fun e => apart (eq.symm.trans e)⟩
      · exact ⟨u,hu,eq⟩
    obtain ⟨w,hw,other⟩ := hasOther
    have hwa : ¬ A w := fun wa => other ((samePart w wa (fun eq => notTarget (eq ▸ hw))).symm)
    obtain ⟨z,hz,zx⟩ := regular_other source x
    exact ⟨w,hw,hwa,z,w,retains hz zx,inserted A x w,fun zw => other ((samePart z hz zx).symm.trans zw)⟩

/-- Among matched cross-part exchanges at most one can leave all gaps in one
part when there are three distinct old holes. -/
theorem at_most_one_regular_blocker {part : V → P} {A : V → Prop} {x y u v z : V}
    (hx : A x) (hz : A z) (xu : x ≠ u) (zx : z ≠ x) (zu : z ≠ u)
    (cross : part x ≠ part y) : Regular part (Swap A x y) ∨ Regular part (Swap A u v) := by
  classical
  by_cases first : Regular part (Swap A x y)
  · exact Or.inl first
  · right
    have matchZ : part z = part y := Classical.byContradiction
      (fun ne => first ⟨z,y,retains hz zx,inserted A x y,ne⟩)
    have different : part x ≠ part z := fun e => cross (e.trans matchZ)
    exact ⟨x,z,retains hx xu,retains hz zu,different⟩

private theorem swap_twice_first {A : V → Prop} {x y w : V} (wa : ¬ A w) :
    Swap (Swap A x w) w y = Swap A x y := by
  funext z
  apply propext
  unfold Swap
  constructor
  · intro h
    rcases h with ⟨prev,nw⟩ | yz
    · rcases prev with ⟨az,zx⟩ | zw
      · exact Or.inl ⟨az,zx⟩
      · exact False.elim (nw zw)
    · exact Or.inr yz
  · rintro (⟨az,zx⟩ | rfl)
    · exact Or.inl ⟨Or.inl ⟨az,zx⟩, fun eq => wa (eq ▸ az)⟩
    · exact Or.inr rfl

private theorem swap_twice_second {A : V → Prop} {x y w : V}
    (xw : x ≠ w) (yx : y ≠ x) (wa : A w) :
    Swap (Swap A w y) x w = Swap A x y := by
  funext z
  apply propext
  unfold Swap
  constructor
  · intro h
    rcases h with ⟨prev,zx⟩ | rfl
    · rcases prev with ⟨az,_⟩ | zy
      · exact Or.inl ⟨az,zx⟩
      · exact Or.inr zy
    · exact Or.inl ⟨wa,Ne.symm xw⟩
  · rintro (⟨az,zx⟩ | rfl)
    · by_cases eq : z = w
      · exact Or.inr eq
      · exact Or.inl ⟨Or.inl ⟨az,eq⟩,zx⟩
    · exact Or.inl ⟨Or.inr rfl,yx⟩

/-- Use an existing gap in another part as a temporary vacancy. The second
gap in another part keeps the intermediate configuration regular. -/
theorem two_slides_via_gap {part : V → P} {A : V → Prop} {x y u v : V}
    (old : A x) (free : ¬ A y) (same : part x = part y)
    (hu : A u) (hv : A v) (uv : u ≠ v)
    (outsideU : part u ≠ part x) (outsideV : part v ≠ part x) :
    ∃ middle, Regular part middle ∧ Slide part A middle ∧ Slide part middle (Swap A x y) := by
  have xu : x ≠ u := fun eq => outsideU (congrArg part eq.symm)
  have yu : y ≠ u := fun eq => outsideU ((congrArg part eq.symm).trans same.symm)
  have yx : y ≠ x := fun eq => free (eq ▸ old)
  let middle := Swap A u y
  refine ⟨middle,⟨v,y,retains hv (Ne.symm uv),inserted A u y,fun e => outsideV (e.trans same.symm)⟩,
    ⟨u,y,hu,free,fun e => outsideU (e.trans same.symm),rfl⟩,x,u,retains old xu,?_,Ne.symm outsideU,?_⟩
  · rintro (⟨_,bad⟩ | eq)
    · exact bad rfl
    · exact yu eq.symm
  · exact (swap_twice_second xu yx hu).symm

/-- Use an occupied vertex in another part, retaining an old gap in the
shared part during the first slide. -/
theorem two_slides_via_occupied {part : V → P} {A : V → Prop} {x y u v : V}
    (old : A x) (free : ¬ A y) (same : part x = part y)
    (occupied : ¬ A u) (outside : part u ≠ part x)
    (hv : A v) (vx : v ≠ x) (inPart : part v = part x) :
    ∃ middle, Regular part middle ∧ Slide part A middle ∧ Slide part middle (Swap A x y) := by
  have yu : y ≠ u := fun eq => outside ((congrArg part eq.symm).trans same.symm)
  let middle := Swap A x u
  refine ⟨middle,⟨v,u,retains hv vx,inserted A x u,fun e => outside (e.symm.trans inPart)⟩,
    ⟨x,u,old,occupied,Ne.symm outside,rfl⟩,u,y,inserted A x u,?_,fun e => outside (e.trans same.symm),?_⟩
  · rintro (⟨hit,_⟩ | rel)
    · exact free hit
    · exact yu rel
  · exact (swap_twice_first occupied).symm

def Two (x y : V) : V → Prop := fun z => z = x ∨ z = y

/-- A two-slide path between disjoint configurations using the same pair of
parts cannot have a regular intermediate state. -/
theorem two_hole_exception {part : V → P} {xi xj yi yj : V} {middle : V → Prop}
    (sameI : part xi = part yi) (sameJ : part xj = part yj)
    (apart : part xi ≠ part xj)
    (disjoint : ∀ z, Two xi xj z → ¬ Two yi yj z)
    (start : Slide part (Two xi xj) middle) (last : Slide part middle (Two yi yj)) :
    ¬ Regular part middle := by
  obtain ⟨a,b,old,free,cross,rfl⟩ := start
  obtain ⟨c,d,_,_,_,eq⟩ := last
  have survives (z : V) (hz : Swap (Two xi xj) a b z) (bad : ¬ Two yi yj z) : z = c := by
    classical
    by_cases e : z = c
    · exact e
    · apply False.elim
      apply bad
      rw [eq]
      exact retains hz e
  have other (z : V) (hz : Two xi xj z) (ne : z ≠ a) : Two yi yj b := by
    have zc := survives z (retains hz ne) (disjoint z hz)
    rw [eq]
    exact retains (inserted (Two xi xj) a b) (fun bc => free ((bc.trans zc.symm).symm ▸ hz))
  have collapse (z : V) (bz : part b = part z)
      (only : ∀ w, Two xi xj w → w ≠ a → w = z) :
      ¬ Regular part (Swap (Two xi xj) a b) := by
    have all (w : V) (hit : Swap (Two xi xj) a b w) : part w = part z := by
      rcases hit with ⟨h,ne⟩ | wb
      · exact congrArg part (only w h ne)
      · exact (congrArg part wb).trans bz
    rintro ⟨u,v,hu,hv,ne⟩
    exact ne ((all u hu).trans (all v hv).symm)
  have ne : xi ≠ xj := fun e => apart (congrArg part e)
  rcases old with ai | aj
  · subst a
    have hit := other xj (Or.inr rfl) (Ne.symm ne)
    have bz : part b = part xj := by
      rcases hit with hi | hj
      · exact False.elim (cross (sameI.trans (congrArg part hi).symm))
      · exact (congrArg part hj).trans sameJ.symm
    exact collapse xj bz (by intro w h b; exact h.resolve_left b)
  · subst a
    have hit := other xi (Or.inl rfl) ne
    have bz : part b = part xi := by
      rcases hit with hi | hj
      · exact (congrArg part hi).trans sameI.symm
      · exact False.elim (cross (sameJ.trans (congrArg part hj).symm))
    exact collapse xi bz (by intro w h b; exact h.resolve_right b)

#print axioms two_hole_exception

end MultipartiteJohnson

#print axioms MultipartiteJohnson.regular_progress
#print axioms MultipartiteJohnson.at_most_one_regular_blocker
#print axioms MultipartiteJohnson.two_slides_via_gap
#print axioms MultipartiteJohnson.two_slides_via_occupied
