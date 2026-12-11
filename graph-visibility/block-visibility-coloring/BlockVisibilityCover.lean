import Std

/-!
The color-class characterization and cover reduction for a block graph.
For a vertex m, side m labels the components of the graph with m deleted.
The block-cut tree gives the two separator properties in SeparatorSystem.
-/

namespace BlockVisibilityCover

abbrev VertexSet (V : Type) := V → Prop

structure SeparatorSystem (V : Type) (adj : V → V → Prop) where
  symm : ∀ {x y}, adj x y → adj y x
  irrefl : ∀ x, ¬ adj x x
  side : V → V → Nat
  edge_same_side : ∀ {m x y}, x ≠ m → y ≠ m → adj x y → side m x = side m y
  nonadjacent_pair_separated :
    ∀ {x y m}, x ≠ y → ¬ adj x y → adj x m → adj m y → side m x ≠ side m y

variable {V : Type} {adj : V → V → Prop}

def WithinTwo (adj : V → V → Prop) (x y : V) : Prop :=
  x = y ∨ adj x y ∨ ∃ m, adj x m ∧ adj m y

def Clique (adj : V → V → Prop) (s : VertexSet V) : Prop :=
  ∀ x y, s x → s y → x ≠ y → adj x y

def VisibleClass (adj : V → V → Prop) (s : VertexSet V) : Prop :=
  ∀ x y, s x → s y → x ≠ y → adj x y ∨ ∃ z, adj x z ∧ adj z y ∧ ¬ s z

private theorem adjacent_ne (sys : SeparatorSystem V adj) {x y : V} (h : adj x y) :
    x ≠ y := by
  intro same
  subst y
  exact sys.irrefl x h

private theorem within_two_of_members {s : VertexSet V} (valid : VisibleClass adj s)
    {x y : V} (hx : s x) (hy : s y) : WithinTwo adj x y := by
  by_cases equal : x = y
  · exact Or.inl equal
  · rcases valid x y hx hy equal with edge | ⟨m, hxm, hmy, _⟩
    · exact Or.inr (Or.inl edge)
    · exact Or.inr (Or.inr ⟨m, hxm, hmy⟩)

private theorem short_path_same_side (sys : SeparatorSystem V adj)
    {m w x : V} (hw : w ≠ m) (hd : ¬ adj w m) (hx : x ≠ m)
    (near : WithinTwo adj w x) : sys.side m w = sys.side m x := by
  rcases near with same | edge | ⟨u, hwu, hux⟩
  · exact congrArg (sys.side m) same
  · exact sys.edge_same_side hw hx edge
  · have hu : u ≠ m := by
      intro equal
      subst u
      exact hd hwu
    exact (sys.edge_same_side hw hu hwu).trans (sys.edge_same_side hu hx hux)

theorem visibility_class_iff (sys : SeparatorSystem V adj) (s : VertexSet V) :
    VisibleClass adj s ↔ Clique adj s ∨ ∃ m, ∀ w, s w → adj m w := by
  classical
  constructor
  · intro valid
    by_cases isClique : Clique adj s
    · exact Or.inl isClique
    · have missing : ∃ x y, s x ∧ s y ∧ x ≠ y ∧ ¬ adj x y := by
        apply Classical.byContradiction
        intro noMissing
        apply isClique
        intro x y hx hy distinct
        exact Classical.byContradiction fun absent =>
          noMissing ⟨x, y, hx, hy, distinct, absent⟩
      obtain ⟨x, y, hx, hy, distinct, absent⟩ := missing
      rcases valid x y hx hy distinct with edge | ⟨m, hxm, hmy, outside⟩
      · exact False.elim (absent edge)
      · refine Or.inr ⟨m, ?_⟩
        intro w hw
        apply Classical.byContradiction
        intro hd
        have notWM : w ≠ m := fun eq => outside (eq ▸ hw)
        have notXM := adjacent_ne sys hxm
        have notYM := adjacent_ne sys (sys.symm hmy)
        have wx := short_path_same_side sys notWM (fun edge => hd (sys.symm edge))
          notXM (within_two_of_members valid hw hx)
        have wy := short_path_same_side sys notWM (fun edge => hd (sys.symm edge))
          notYM (within_two_of_members valid hw hy)
        exact (sys.nonadjacent_pair_separated distinct absent hxm hmy) (wx.symm.trans wy)
  · rintro (clique | ⟨m, neighbors⟩) x y hx hy distinct
    · exact Or.inl (clique x y hx hy distinct)
    · exact Or.inr ⟨m, sys.symm (neighbors x hx), neighbors y hy,
        fun hm => sys.irrefl m (neighbors m hm)⟩

def HasColoring (adj : V → V → Prop) (k : Nat) : Prop :=
  ∃ c : V → Fin k, ∀ i, VisibleClass adj (fun x => c x = i)

def IsCoverPiece (adj : V → V → Prop) (s : VertexSet V) : Prop :=
  Clique adj s ∨ ∃ m, s = adj m

def HasCover (adj : V → V → Prop) (k : Nat) : Prop :=
  ∃ parts : Fin k → VertexSet V,
    (∀ i, IsCoverPiece adj (parts i)) ∧ (∀ v, ∃ i, parts i v)

theorem colorability_iff_cover (sys : SeparatorSystem V adj) (k : Nat) :
    HasColoring adj k ↔ HasCover adj k := by
  classical
  constructor
  · rintro ⟨c, valid⟩
    have supersets (i : Fin k) : ∃ piece, IsCoverPiece adj piece ∧ ∀ v, c v = i → piece v := by
      rcases (visibility_class_iff sys _).mp (valid i) with cli | ⟨m, neighbors⟩
      · exact ⟨fun x => c x = i, Or.inl cli, fun _ h => h⟩
      · exact ⟨adj m, Or.inr ⟨m, rfl⟩, neighbors⟩
    refine ⟨fun i => Classical.choose (supersets i),
      fun i => (Classical.choose_spec (supersets i)).1, ?_⟩
    intro v
    exact ⟨c v, (Classical.choose_spec (supersets (c v))).2 v rfl⟩
  · rintro ⟨parts, form, covered⟩
    let c (v : V) := Classical.choose (covered v)
    have hc (v : V) : parts (c v) v := Classical.choose_spec (covered v)
    refine ⟨c, fun i => (visibility_class_iff sys _).mpr ?_⟩
    rcases form i with cli | ⟨m, equal⟩
    · refine Or.inl (fun x y hx hy distinct => cli x y ?_ ?_ distinct)
      · simpa only [← hx] using hc x
      · simpa only [← hy] using hc y
    · refine Or.inr ⟨m, fun x hx => ?_⟩
      have member : parts i x := by simpa only [← hx] using hc x
      simpa only [equal] using member

def blockSignal (selectedBlock selectedVertex : Bool) (otherCenters : Nat) : Bool :=
  selectedBlock ||
    decide (selectedVertex.toNat < min 2 (selectedVertex.toNat + otherCenters))

/-- The saturated total at a block is sufficient to decide vertex coverage. -/
theorem block_signal_correct (b selected : Bool) (otherCenters : Nat) :
    blockSignal b selected otherCenters = true ↔ b = true ∨ 0 < otherCenters := by
  cases b <;> cases selected <;> simp [blockSignal] <;> omega

def OutsideNeighborhoods (adj : V → V → Prop) {d : Nat}
    (centers : Fin d → V) (x : V) : Prop :=
  ∀ i, ¬ adj (centers i) x

/-- The residual constraint permits covering the remaining vertices
with cliques, while each center already supplies one neighborhood. -/
def ResidualCliqueCover (adj : V → V → Prop) {d : Nat}
    (centers : Fin d → V) (k : Nat) : Prop :=
  ∃ parts : Fin k → VertexSet V, (∀ i, Clique adj (parts i)) ∧
    ∀ x, OutsideNeighborhoods adj centers x → ∃ i, parts i x

theorem residual_cover_to_color (sys : SeparatorSystem V adj)
    {d k : Nat} (centers : Fin d → V)
    (residual : ResidualCliqueCover adj centers k) :
    HasColoring adj (d + k) := by
  classical
  obtain ⟨cliques, hcliques, covers⟩ := residual
  let pieces (j : Fin (d + k)) : VertexSet V :=
    if h : j.val < d then adj (centers ⟨j.val, h⟩) else cliques ⟨j.val - d, by omega⟩
  apply (colorability_iff_cover sys (d + k)).mpr
  refine ⟨pieces, ?_, ?_⟩
  · intro j
    unfold pieces
    split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl (hcliques _)
  · intro x
    by_cases hex : ∃ i, adj (centers i) x
    · obtain ⟨i, hi⟩ := hex
      let j : Fin (d + k) := ⟨i.val, by have := i.isLt; omega⟩
      refine ⟨j, ?_⟩
      simpa [pieces, j, i.isLt] using hi
    · have outside : OutsideNeighborhoods adj centers x := fun i hi => hex ⟨i, hi⟩
      obtain ⟨i, hi⟩ := covers x outside
      let j : Fin (d + k) := ⟨d + i.val, by have := i.isLt; omega⟩
      refine ⟨j, ?_⟩
      have notLeft : ¬ d + i.val < d := by omega
      have hindex (h : d + i.val - d < k) : (⟨d + i.val - d, h⟩ : Fin k) = i :=
        Fin.ext (show d + i.val - d = i.val by omega)
      simpa [pieces, j, notLeft, hindex] using hi

#print axioms visibility_class_iff
#print axioms colorability_iff_cover
#print axioms block_signal_correct
#print axioms residual_cover_to_color

end BlockVisibilityCover
