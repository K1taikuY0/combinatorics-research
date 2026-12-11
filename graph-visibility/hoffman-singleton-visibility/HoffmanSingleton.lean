import Std

namespace HoffmanSingleton

abbrev Vertex := Fin 50

def vertices : List Vertex := List.finRange 50

private theorem mem_vertices (v : Vertex) : v ∈ vertices := by
  exact List.mem_ofFn.mpr ⟨v, rfl⟩

/-- Vertices 0–24 are pentagons and 25–49 are pentagrams. -/
def adjacent (u v : Vertex) : Bool :=
  let i := u.val / 5 % 5
  let x := u.val % 5
  let j := v.val / 5 % 5
  let y := v.val % 5
  if u.val < 25 then
    if v.val < 25 then
      i == j && ((x + 1) % 5 == y || (y + 1) % 5 == x)
    else
      (x + i * j) % 5 == y
  else
    if v.val < 25 then
      (y + j * i) % 5 == x
    else
      i == j && ((x + 2) % 5 == y || (y + 2) % 5 == x)

def neighbors (v : Vertex) : List Vertex :=
  vertices.filter (adjacent v)

private theorem mem_neighbors {v w : Vertex} : w ∈ neighbors v ↔ adjacent v w = true := by
  simp [neighbors, mem_vertices]

def common (u v : Vertex) : List Vertex :=
  vertices.filter (fun w => adjacent u w && adjacent v w)

private theorem mem_common {u v w : Vertex} :
    w ∈ common u v ↔ adjacent u w = true ∧ adjacent v w = true := by
  simp [common, mem_vertices]

theorem symmetric (u v : Vertex) : adjacent u v = adjacent v u := by
  have check : vertices.all (fun a => vertices.all (fun b => adjacent a b == adjacent b a)) = true := by
    native_decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp check u (mem_vertices u)) v (mem_vertices v))

theorem irreflexive (v : Vertex) : adjacent v v = false := by
  have check : vertices.all (fun a => !adjacent a a) = true := by native_decide
  simpa using List.all_eq_true.mp check v (mem_vertices v)

theorem degree (v : Vertex) : (neighbors v).length = 7 := by
  have check : vertices.all (fun a => (neighbors a).length == 7) = true := by native_decide
  exact beq_iff_eq.mp (List.all_eq_true.mp check v (mem_vertices v))

theorem common_count {u v : Vertex} (different : u ≠ v) :
    (common u v).length = if adjacent u v then 0 else 1 := by
  have check : vertices.all (fun a => vertices.all (fun b =>
      a == b || (common a b).length == (if adjacent a b then 0 else 1))) = true := by
    native_decide
  have checked := List.all_eq_true.mp (List.all_eq_true.mp check u (mem_vertices u)) v (mem_vertices v)
  simpa [different] using checked

private theorem neighbors_nodup (v : Vertex) : (neighbors v).Nodup := by
  have nd : vertices.Nodup := by native_decide
  exact nd.filter (adjacent v)

private theorem uniq_of_length_le_one {l : List α} (small : l.length ≤ 1) :
    ∀ {u v : α}, u ∈ l → v ∈ l → u = v := by
  cases l with
  | nil => simp
  | cons a tail =>
    have empty : tail = [] := List.length_eq_zero_iff.mp (by simpa using small)
    subst tail
    simp

def DefectOne [BEq C] (paint : Vertex → C) : Prop :=
  ∀ v, (neighbors v).countP (fun w => paint w == paint v) ≤ 1

def VisibleColor (paint : Vertex → C) : Prop :=
  ∀ u v, u ≠ v → paint u = paint v → adjacent u v = true ∨
    ∃ w, adjacent u w = true ∧ adjacent v w = true ∧ paint w ≠ paint u

theorem visible_iff_defect [BEq C] [LawfulBEq C] (paint : Vertex → C) :
    VisibleColor paint ↔ DefectOne paint := by
  constructor
  · intro visible x
    let selected := (neighbors x).filter (fun w => paint w == paint x)
    change (neighbors x).countP _ ≤ 1
    rw [List.countP_eq_length_filter]
    change selected.length ≤ 1
    have nd : selected.Nodup := (neighbors_nodup x).filter _
    have member {u : Vertex} (h : u ∈ selected) : adjacent u x = true ∧ paint u = paint x := by
      have ⟨inList, color⟩ := List.mem_filter.mp h
      exact ⟨(symmetric u x).trans (mem_neighbors.mp inList), beq_iff_eq.mp color⟩
    cases shape : selected with
    | nil => simp
    | cons u rest =>
      cases tail : rest with
      | nil => simp
      | cons v others =>
        have nd' : (u :: v :: others).Nodup := by simpa only [shape, tail] using nd
        have uv : u ≠ v := by
          exact fun e => (List.nodup_cons.mp nd').1 (by simp [e])
        have ⟨ux, colorU⟩ := member (by simp [shape, tail] : u ∈ selected)
        have ⟨vx, colorV⟩ := member (by simp [shape, tail] : v ∈ selected)
        have xCommon := mem_common.mpr ⟨ux, vx⟩
        have count := common_count uv
        have nonempty := List.length_pos_iff_exists_mem.mpr ⟨x, xCommon⟩
        have notAdjacent : adjacent u v = false := by
          cases edge : adjacent u v
          · rfl
          · have empty : (common u v).length = 0 := by simpa [edge] using count
            exact False.elim ((Nat.ne_of_gt nonempty) empty)
        have one : (common u v).length = 1 := by simpa [notAdjacent] using count
        rcases visible u v uv (colorU.trans colorV.symm) with edge | ⟨w, uw, vw, different⟩
        · simp [notAdjacent] at edge
        · have wx := uniq_of_length_le_one (Nat.le_of_eq one) (mem_common.mpr ⟨uw, vw⟩) xCommon
          exact False.elim (different (wx ▸ colorU.symm))
  · intro defect u v uv same
    cases edge : adjacent u v
    · right
      have cnt := common_count uv
      rw [edge] at cnt
      obtain ⟨w, wk⟩ := List.length_eq_one_iff.mp (by simpa using cnt)
      have ⟨uw, vw⟩ := mem_common.mp (show w ∈ common u v by simp [wk])
      refine ⟨w, uw, vw, fun color => ?_⟩
      let selected := (neighbors w).filter (fun a => paint a == paint w)
      have bound : selected.length ≤ 1 := by
        simpa only [selected, ← List.countP_eq_length_filter] using defect w
      apply uv (uniq_of_length_le_one bound ?_ ?_)
      · exact List.mem_filter.mpr ⟨mem_neighbors.mpr ((symmetric w u).trans uw), beq_iff_eq.mpr color.symm⟩
      · exact List.mem_filter.mpr ⟨mem_neighbors.mpr ((symmetric w v).trans vw), beq_iff_eq.mpr (same.symm.trans color.symm)⟩
    · exact Or.inl rfl

private def branch (root neighbor : Vertex) : List Vertex :=
  (neighbors neighbor).erase root

private def radial (root : Vertex) : List Vertex :=
  root :: (neighbors root ++ (neighbors root).flatMap (branch root))

private theorem radial_perm (root : Vertex) : (radial root).Perm vertices := by
  let order : Vertex → Vertex → Bool := fun a b => a.val ≤ b.val
  have checked : vertices.all (fun v => (radial v).mergeSort order == vertices) = true := by
    native_decide
  have eq := beq_iff_eq.mp (List.all_eq_true.mp checked root (mem_vertices root))
  exact (List.mergeSort_perm (radial root) order).symm.trans (eq ▸ List.Perm.refl vertices)

private theorem count_branches (root : Vertex) (good : Vertex → Bool) (opposite : Vertex → Bool)
    (xs : List Vertex) (bound : ∀ v ∈ xs, opposite v = true →
      5 ≤ (branch root v).countP good) :
    5 * xs.countP opposite ≤ (xs.flatMap (branch root)).countP good := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have lowerTail := ih (fun v hv => bound v (List.mem_cons_of_mem x hv))
    cases h : opposite x
    · rw [List.flatMap_cons, List.countP_append, List.countP_cons]
      simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · have lowerHead := bound x (by simp) h
      rw [List.flatMap_cons, List.countP_append, List.countP_cons]
      simp only [h, ↓reduceIte]
      omega

private theorem count_partition (l : List α) (p : α → Bool) :
    l.length = l.countP p + l.countP (fun a => !p a) := by
  induction l with
  | nil => simp
  | cons head tail ih =>
    cases hit : p head <;> simp [List.countP_cons, hit, ih] <;> omega

private theorem large_color_class (paint : Vertex → Bool) (valid : DefectOne paint) (root : Vertex) :
    31 ≤ vertices.countP (fun w => paint w == paint root) := by
  let good := fun w => paint w == paint root
  let opposite := fun w => !good w
  have len : (neighbors root).length = 7 := degree root
  have sum := count_partition (neighbors root) good
  have own : (neighbors root).countP good ≤ 1 := valid root
  have many : 6 ≤ (neighbors root).countP opposite := by
    change _ ≤ (neighbors root).countP (fun w => !good w)
    omega
  have perBranch (v : Vertex) (hv : v ∈ neighbors root) (wrong : opposite v = true) :
      5 ≤ (branch root v).countP good := by
    have back : root ∈ neighbors v := mem_neighbors.mpr ((symmetric v root).trans (mem_neighbors.mp hv))
    have six : (branch root v).length = 6 := by simp [branch, List.length_erase_of_mem back, degree]
    have other : (branch root v).countP (fun w => paint w == paint v) ≤ 1 :=
      Nat.le_trans (List.Sublist.countP_le List.erase_sublist) (valid v)
    have flip (w : Vertex) : (paint w == paint v) = !good w := by
      simp only [opposite, good, Bool.not_eq_true'] at wrong
      cases hc : paint root <;> cases hv : paint v <;> cases hw : paint w <;>
        simp_all [good]
    have localized := count_partition (branch root v) good
    have equalCount : (branch root v).countP (fun w => paint w == paint v) =
        (branch root v).countP (fun a => !good a) :=
      List.countP_congr (fun w _ => by rw [flip])
    omega
  have branches := count_branches root good opposite (neighbors root) perBranch
  have sameCount := (radial_perm root).countP_eq good
  rw [radial, List.countP_cons_of_pos (p := good) (show good root = true by simp [good]), List.countP_append] at sameCount
  change 31 ≤ vertices.countP good
  omega

theorem no_two_defect (paint : Vertex → Bool) : ¬ DefectOne paint := by
  intro valid
  let root : Vertex := 0
  let good := fun w => paint w == paint root
  have dividing := count_partition (neighbors root) good
  have rootDegree := degree root
  have rootDefect := valid root
  have hasOpposite : 0 < (neighbors root).countP (fun w => !good w) := by
    change (neighbors root).countP good ≤ 1 at rootDefect
    omega
  obtain ⟨v, _, different⟩ := List.countP_pos_iff.mp hasOpposite
  have rootCount := large_color_class paint valid root
  have oppCount := large_color_class paint valid v
  have opposite (w : Vertex) : (paint w == paint v) = !good w := by
    simp only [good, Bool.not_eq_true'] at different
    cases hc : paint root <;> cases hv : paint v <;> cases hw : paint w <;>
      simp_all [good]
  have oppositeCount : vertices.countP (fun w => paint w == paint v) =
      vertices.countP (fun w => !good w) :=
    List.countP_congr (fun w _ => by rw [opposite])
  have total := count_partition vertices good
  have size : vertices.length = 50 := List.length_finRange
  change 31 ≤ vertices.countP good at rootCount
  omega

def witness : Vertex → Fin 3 := fun v =>
  (#[0,1,2,0,1, 1,0,2,1,2, 1,0,0,2,1, 0,1,0,2,1, 0,1,0,2,1,
     2,2,1,0,0, 1,0,0,2,2, 2,1,0,2,0, 0,0,1,2,2, 1,0,0,2,2] : Array (Fin 3))[v.val]!

theorem witness_defect : DefectOne witness := by
  have check : vertices.all (fun v => decide ((neighbors v).countP
      (fun w => witness w == witness v) ≤ 1)) = true := by native_decide
  intro v
  exact of_decide_eq_true (List.all_eq_true.mp check v (mem_vertices v))

theorem witness_visible : VisibleColor witness :=
  (visible_iff_defect witness).mpr witness_defect

theorem no_two_visible (paint : Vertex → Bool) : ¬ VisibleColor paint :=
  fun vis => no_two_defect paint ((visible_iff_defect paint).mp vis)

theorem minimum_colors (k : Nat) : (∃ paint : Vertex → Fin k, VisibleColor paint) ↔ 3 ≤ k := by
  constructor
  · rintro ⟨paint, valid⟩
    by_cases enough : 3 ≤ k
    · exact enough
    exfalso
    let encode : Fin k → Bool := fun c => c.val == 1
    have reflect {u v : Fin k} (same : encode u = encode v) : u = v := by
      have hu := u.isLt
      have hv := v.isLt
      apply Fin.ext
      by_cases one : u.val = 1 <;> by_cases two : v.val = 1 <;>
        simp_all [encode] <;> omega
    apply no_two_visible (encode ∘ paint)
    intro u v uv same
    rcases valid u v uv (reflect same) with edge | ⟨w, uw, vw, different⟩
    · exact Or.inl edge
    · exact Or.inr ⟨w, uw, vw, fun eq => different (reflect eq)⟩
  · intro enough
    let lift : Fin 3 → Fin k := fun c => ⟨c.val, Nat.lt_of_lt_of_le c.isLt enough⟩
    refine ⟨lift ∘ witness, fun u v uv same => ?_⟩
    have sameColor : witness u = witness v :=
      Fin.ext (congrArg (fun c : Fin k => c.val) same)
    rcases witness_visible u v uv sameColor with edge | ⟨w, uw, vw, different⟩
    · exact Or.inl edge
    · exact Or.inr ⟨w, uw, vw, fun eq => different (Fin.ext (congrArg (fun c : Fin k => c.val) eq))⟩

theorem minimum_defect_colors (k : Nat) :
    (∃ paint : Vertex → Fin k, DefectOne paint) ↔ 3 ≤ k := by
  rw [← minimum_colors k]
  constructor
  · rintro ⟨paint, valid⟩
    exact ⟨paint, (visible_iff_defect paint).mpr valid⟩
  · rintro ⟨paint, valid⟩
    exact ⟨paint, (visible_iff_defect paint).mp valid⟩

end HoffmanSingleton

#print axioms HoffmanSingleton.minimum_colors
#print axioms HoffmanSingleton.minimum_defect_colors
