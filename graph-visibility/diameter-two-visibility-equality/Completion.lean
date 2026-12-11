import Std

namespace DiameterTwoVisibility

variable {U : Type} {k : Nat}

structure Core (U : Type) (k : Nat) where
  adjacent : U → U → Prop
  pigment : U → Fin k
  symmetric : ∀ {u v}, adjacent u v → adjacent v u
  proper : ∀ {u v}, adjacent u v → pigment u ≠ pigment v
  surjective : ∀ t, ∃ u, pigment u = t

def Core.Distant (g : Core U k) (u v : U) : Prop :=
  ¬ g.adjacent u v ∧ ¬ ∃ w, g.adjacent u w ∧ g.adjacent v w

inductive Connector (g : Core U k)
  | one (owner : U) (t : Fin k) (available : g.pigment owner ≠ t)
  | two (u v : U) (t : Fin k) (distinct : u ≠ v)
      (far : g.Distant u v) (forU : g.pigment u ≠ t) (forV : g.pigment v ≠ t)

def Connector.pigment {g : Core U k} : Connector g → Fin k
  | .one _ t _ | .two _ _ t _ _ _ _ => t

def Connector.touches {g : Core U k} : Connector g → U → Prop
  | .one owner _ _, u => u = owner
  | .two u v _ _ _ _ _, x => x = u ∨ x = v

inductive Vertex (g : Core U k)
  | core (u : U)
  | connector (c : Connector g)

variable {g : Core U k}

def pigment : Vertex g → Fin k
  | .core u => g.pigment u
  | .connector c => c.pigment

def Adjacent : Vertex g → Vertex g → Prop
  | .core u, .core v => g.adjacent u v
  | .core u, .connector c | .connector c, .core u => c.touches u
  | .connector c, .connector d => c.pigment ≠ d.pigment

theorem symmetric {x y : Vertex g} : Adjacent x y → Adjacent y x := by
  cases x <;> cases y <;> simp [Adjacent]
  · exact g.symmetric
  · exact Ne.symm

private theorem separate {c : Connector g} {u : U}
    (h : c.touches u) : g.pigment u ≠ c.pigment := by
  cases c with
  | one owner t available =>
    change u = owner at h
    subst u
    exact available
  | two x y t distinct far forX forY =>
    change u = x ∨ u = y at h
    rcases h with rfl | rfl
    · exact forX
    · exact forY

theorem proper {x y : Vertex g} : Adjacent x y → pigment x ≠ pigment y := by
  cases x <;> cases y <;> simp [Adjacent, pigment]
  · exact g.proper
  · exact separate
  · exact fun h => (separate h).symm

private theorem third (hk : 3 ≤ k) (a b : Fin k) :
    ∃ c : Fin k, a ≠ c ∧ b ≠ c := by
  let c0 : Fin k := ⟨0, by omega⟩
  let c1 : Fin k := ⟨1, by omega⟩
  let c2 : Fin k := ⟨2, by omega⟩
  have d01 : c0 ≠ c1 := by
    intro e
    have h : (0 : Nat) = 1 := congrArg Fin.val e
    omega
  have d02 : c0 ≠ c2 := by
    intro e
    have h : (0 : Nat) = 2 := congrArg Fin.val e
    omega
  have d12 : c1 ≠ c2 := by
    intro e
    have h : (1 : Nat) = 2 := congrArg Fin.val e
    omega
  by_cases ha : a = c0
  · subst a
    by_cases hb : b = c1
    · exact ⟨c2, d02, by simpa [hb] using d12⟩
    · exact ⟨c1, d01, hb⟩
  · by_cases hb : b = c0
    · subst b
      by_cases hc : a = c1
      · exact ⟨c2, by simpa [hc] using d12, d02⟩
      · exact ⟨c1, hc, d01⟩
    · exact ⟨c0, ha, hb⟩

def Reaches (x y : Vertex g) : Prop :=
  x = y ∨ Adjacent x y ∨ ∃ w, Adjacent x w ∧ Adjacent y w

private theorem Reaches.symm {x y : Vertex g} : Reaches x y → Reaches y x := by
  rintro (eq | edge | ⟨w, xw, yw⟩)
  · exact Or.inl eq.symm
  · exact Or.inr (Or.inl (symmetric edge))
  · exact Or.inr (Or.inr ⟨w, yw, xw⟩)

private theorem core_core (hk : 3 ≤ k) (u v : U) :
    Reaches (Vertex.core (g := g) u) (.core v) := by
  classical
  by_cases h : u = v
  · exact Or.inl (congrArg Vertex.core h)
  by_cases hnear : g.adjacent u v ∨ (∃ w, g.adjacent u w ∧ g.adjacent v w)
  · rcases hnear with e | ⟨w, uw, vw⟩
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨.core w, uw, vw⟩)
  · obtain ⟨t, hu, hv⟩ := third hk (g.pigment u) (g.pigment v)
    exact Or.inr (Or.inr ⟨.connector (.two u v t h ⟨fun e => hnear (.inl e),
      fun e => hnear (.inr e)⟩ hu hv), Or.inl rfl, Or.inr rfl⟩)

private theorem core_connector (hk : 3 ≤ k) (u : U) (c : Connector g) :
    Reaches (.core u) (.connector c) := by
  obtain ⟨t, hu, hc⟩ := third hk (g.pigment u) c.pigment
  exact Or.inr (Or.inr ⟨.connector (.one u t hu), rfl, hc⟩)

private theorem connectors (hk : 3 ≤ k) (c d : Connector g) :
    Reaches (.connector c) (.connector d) := by
  obtain ⟨t, hc, hd⟩ := third hk c.pigment d.pigment
  obtain ⟨s, ht, _⟩ := third hk t t
  obtain ⟨u, hu⟩ := g.surjective s
  exact Or.inr (Or.inr ⟨.connector (.one u t (by rw [hu]; exact ht.symm)), hc, hd⟩)

/-- The completion has diameter at most two. -/
theorem reaches (hk : 3 ≤ k) (x y : Vertex g) : Reaches x y := by
  cases x with
  | core u =>
    cases y with
    | core v => exact core_core hk u v
    | connector c => exact core_connector hk u c
  | connector c =>
    cases y with
    | core u => exact (core_connector hk u c).symm
    | connector d => exact connectors hk c d

private theorem no_connector {c : Connector g} {x y w : U}
    (different : x ≠ y) (xw : g.adjacent x w) (yw : g.adjacent y w)
    (cx : c.touches x) (cy : c.touches y) : False := by
  cases c with
  | one u t available =>
    change x = u at cx
    change y = u at cy
    exact different (cx.trans cy.symm)
  | two u v t distinct far forU forV =>
    change x = u ∨ x = v at cx
    change y = u ∨ y = v at cy
    rcases cx with rfl | rfl <;> rcases cy with rfl | rfl
    · exact different rfl
    · exact far.2 ⟨w, xw, yw⟩
    · exact far.2 ⟨w, yw, xw⟩
    · exact different rfl

/-- An existing common neighbour for a distinct core pair blocks all new ones. -/
theorem common_neighbor_stays_core {x y w : U} (different : x ≠ y)
    (xw : g.adjacent x w) (yw : g.adjacent y w)
    {z : Vertex g} (xz : Adjacent (.core x) z) (yz : Adjacent (.core y) z) :
    ∃ s : U, z = .core s ∧ g.adjacent x s ∧ g.adjacent y s := by
  cases z with
  | core s => exact ⟨s, rfl, xz, yz⟩
  | connector c => exact False.elim (no_connector different xw yw xz yz)

def VisibilityColoring {α : Type} (f : Vertex g → α) : Prop :=
  ∀ x y, x ≠ y → ¬ Adjacent x y → f x = f y →
    ∃ w, Adjacent x w ∧ Adjacent y w ∧ f w ≠ f x

theorem proper_colouring_is_visibility (hk : 3 ≤ k) :
    VisibilityColoring (pigment (g := g)) := by
  intro x y different nonedge _
  rcases reaches hk x y with same | edge | ⟨w, xw, yw⟩
  · exact False.elim (different same)
  · exact False.elim (nonedge edge)
  · exact ⟨w, xw, yw, (proper xw).symm⟩

theorem protected_triple_not_monochromatic {α : Type} {f : Vertex g → α}
    (hf : VisibilityColoring f) {x y w : U} (different : x ≠ y)
    (nonedge : ¬ g.adjacent x y)
    (xw : g.adjacent x w) (yw : g.adjacent y w)
    (unique : ∀ s, g.adjacent x s → g.adjacent y s → s = w) :
    ¬ (f (.core x) = f (.core y) ∧ f (.core x) = f (.core w)) := by
  rintro ⟨hxy, hxw⟩
  have ne : (Vertex.core x : Vertex g) ≠ .core y := by
    intro eq
    cases eq
    exact different rfl
  obtain ⟨z, h1, h2, hz⟩ := hf (.core x) (.core y) ne nonedge hxy
  obtain ⟨s, rfl, hsx, hsy⟩ := common_neighbor_stays_core different xw yw h1 h2
  obtain rfl := unique s hsx hsy
  exact hz hxw.symm

structure Triple (U : Type) where
  left : U
  right : U
  center : U
  distinct : left ≠ right
  left_center : left ≠ center
  right_center : right ≠ center

def Triple.has (e : Triple U) (u : U) : Prop :=
  u = e.left ∨ u = e.right ∨ u = e.center

def Triple.spoke (e : Triple U) (u v : U) : Prop :=
  (u = e.left ∨ u = e.right) ∧ v = e.center ∨
    (v = e.left ∨ v = e.right) ∧ u = e.center

variable {H : Triple U → Prop}

def Linear (H : Triple U → Prop) : Prop :=
  ∀ {e f : Triple U} {x y : U}, H e → H f → x ≠ y →
    e.has x → e.has y → f.has x → f.has y → e = f

def NoBergeTriangle (H : Triple U → Prop) : Prop :=
  ∀ {e f j : Triple U} {x y z : U},
    H e → H f → H j → e ≠ f → e ≠ j → f ≠ j →
    x ≠ y → x ≠ z → y ≠ z →
    e.has x → e.has y → f.has x → f.has z → j.has y → j.has z → False

def coreEdge (H : Triple U → Prop) (u v : U) : Prop :=
  ∃ e, H e ∧ e.spoke u v

private theorem Triple.spoke_symm {e : Triple U} {u v : U} :
    e.spoke u v → e.spoke v u := Or.symm

private theorem Triple.spoke_left {e : Triple U} {u v : U} (h : e.spoke u v) :
    e.has u := by
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · exact h.elim Or.inl (fun h => Or.inr (Or.inl h))
  · exact Or.inr (Or.inr h)

private theorem Triple.spoke_distinct {e : Triple U} {u v : U} (h : e.spoke u v) :
    u ≠ v := by
  rintro rfl
  rcases h with ⟨rfl | rfl, bad⟩ | ⟨rfl | rfl, bad⟩
  · exact e.left_center bad
  · exact e.right_center bad
  · exact e.left_center bad
  · exact e.right_center bad

private theorem Triple.leaf_spoke {e : Triple U} {u v : U} (h : e.spoke u v)
    (hu : u ≠ e.center) : v = e.center :=
  h.elim And.right (fun h => False.elim (hu h.2))

private theorem encoded_nonedge {e : Triple U} (linearity : Linear H) (he : H e) :
    ¬ coreEdge H e.left e.right := by
  rintro ⟨f, hf, p⟩
  have eq : e = f := linearity he hf e.distinct (Or.inl rfl) (Or.inr (Or.inl rfl))
    (Triple.spoke_left p) (Triple.spoke_left (Triple.spoke_symm p))
  subst f
  exact e.right_center (Triple.leaf_spoke p e.left_center)

private theorem encoded_common {e : Triple U} (linearity : Linear H)
    (noTriangle : NoBergeTriangle H) (he : H e) {z : U}
    (left : coreEdge H e.left z) (right : coreEdge H e.right z) : z = e.center := by
  apply Classical.byContradiction
  intro hz
  obtain ⟨f, hf, p⟩ := left
  obtain ⟨j, hj, q⟩ := right
  have ef : e ≠ f := by
    rintro rfl
    exact hz (Triple.leaf_spoke p e.left_center)
  have ej : e ≠ j := by
    rintro rfl
    exact hz (Triple.leaf_spoke q e.right_center)
  have fj : f ≠ j := by
    rintro rfl
    exact ef (linearity he hf e.distinct (Or.inl rfl) (Or.inr (Or.inl rfl))
      (Triple.spoke_left p) (Triple.spoke_left q))
  exact noTriangle he hf hj ef ej fj e.distinct (Triple.spoke_distinct p) (Triple.spoke_distinct q)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Triple.spoke_left p) (Triple.spoke_left (Triple.spoke_symm p))
    (Triple.spoke_left q) (Triple.spoke_left (Triple.spoke_symm q))

def encodedCore (H : Triple U → Prop) (colour : U → Fin k) (surj : ∀ t, ∃ u, colour u = t)
    (chosen : ∀ e, H e → colour e.left ≠ colour e.center ∧ colour e.right ≠ colour e.center) :
    Core U k where
  adjacent := coreEdge H
  pigment := colour
  symmetric := fun ⟨e, eIn, spoke⟩ => ⟨e, eIn, Triple.spoke_symm spoke⟩
  proper := by
    intro u v h
    obtain ⟨e, eIn, spoke⟩ := h
    rcases spoke with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · exact (chosen e eIn).1
    · exact (chosen e eIn).2
    · exact (chosen e eIn).1.symm
    · exact (chosen e eIn).2.symm
  surjective := surj

/-- The completion transfers visibility colourings to weak hypergraph colourings. -/
theorem encoded_triple_not_monochromatic {α : Type} {colour : U → Fin k}
    {surj : ∀ t, ∃ u, colour u = t}
    {chosen : ∀ e, H e → colour e.left ≠ colour e.center ∧ colour e.right ≠ colour e.center}
    (linearity : Linear H) (noTriangle : NoBergeTriangle H)
    {f : Vertex (encodedCore H colour surj chosen) → α} (hf : VisibilityColoring f)
    {e : Triple U} (he : H e) :
    ¬ (f (.core e.left) = f (.core e.right) ∧ f (.core e.left) = f (.core e.center)) := by
  exact protected_triple_not_monochromatic hf e.distinct (encoded_nonedge linearity he)
    ⟨e, he, Or.inl ⟨Or.inl rfl, rfl⟩⟩ ⟨e, he, Or.inl ⟨Or.inr rfl, rfl⟩⟩
    (fun _ => encoded_common linearity noTriangle he)

theorem encoded_no_smaller_visibility {m : Nat} {colour : U → Fin k}
    {surj : ∀ t, ∃ u, colour u = t}
    {chosen : ∀ e, H e → colour e.left ≠ colour e.center ∧ colour e.right ≠ colour e.center}
    (linearity : Linear H) (noTriangle : NoBergeTriangle H)
    (lower : ∀ c : U → Fin m, ∃ e, H e ∧ c e.left = c e.right ∧ c e.left = c e.center) :
    ¬ ∃ f : Vertex (encodedCore H colour surj chosen) → Fin m, VisibilityColoring f := by
  rintro ⟨f, hf⟩
  obtain ⟨e, he, eq, same⟩ := lower (fun u => f (.core u))
  exact encoded_triple_not_monochromatic linearity noTriangle hf he ⟨eq, same⟩

end DiameterTwoVisibility

#print axioms DiameterTwoVisibility.proper
#print axioms DiameterTwoVisibility.reaches
#print axioms DiameterTwoVisibility.proper_colouring_is_visibility
#print axioms DiameterTwoVisibility.protected_triple_not_monochromatic
#print axioms DiameterTwoVisibility.encoded_triple_not_monochromatic
#print axioms DiameterTwoVisibility.encoded_no_smaller_visibility
