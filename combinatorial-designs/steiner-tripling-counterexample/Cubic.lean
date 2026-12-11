import Std

namespace SteinerCubic

abbrev F₃ := Fin 3
abbrev Block := F₃ × F₃ × F₃
abbrev Vector := Block × Block
abbrev Point := Vector × F₃

def badd (x y : Block) : Block := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
def bneg (x : Block) : Block := (0-x.1,0-x.2.1,0-x.2.2)
def bnegSum (x y : Block) : Block := bneg (badd x y)
def bzero : Block := (0,0,0)

def vadd (x y : Vector) : Vector := (badd x.1 y.1,badd x.2 y.2)
def vneg (x : Vector) : Vector := (bneg x.1,bneg x.2)
def vnegSum (x y : Vector) : Vector := vneg (vadd x y)
def vzero : Vector := (bzero,bzero)

def wedge (x y : Block) : F₃ := x.2.1*y.2.2 - x.2.2*y.2.1
def blockTwist (x y : Block) : F₃ := (x.1-y.1)*wedge x y
def blockVolume (x y z : Block) : F₃ := z.1*wedge x y + x.1*wedge y z - y.1*wedge x z
def blockQuadratic (a x : Block) : F₃ := x.1*wedge a x

def twist (x y : Vector) : F₃ := blockTwist x.1 y.1+blockTwist x.2 y.2
def volume (x y z : Vector) : F₃ := blockVolume x.1 y.1 z.1+blockVolume x.2 y.2 z.2
def quadratic (a x : Vector) : F₃ := blockQuadratic a.1 x.1+blockQuadratic a.2 x.2

def pair (x y : Point) : Point :=
  (vnegSum x.1 y.1,(0-x.2-y.2)-twist x.1 y.1)

private theorem negSum_idem_sc : ∀ x : F₃, 0-(x+x) = x := by native_decide
private theorem negSum_comm_sc : ∀ x y : F₃, 0-(x+y) = 0-(y+x) := by native_decide
private theorem negSum_inv_sc : ∀ x y : F₃, 0-(x+(0-(x+y))) = y := by native_decide
private theorem add_assoc_sc : ∀ x y z : F₃, x+y+z = x+(y+z) := by native_decide
private theorem add_zero_sc : ∀ x : F₃, x+0 = x := by native_decide
private theorem zero_add_sc : ∀ x : F₃, 0+x = x := by native_decide
private theorem neg_zero_sc : 0-(0:F₃) = 0 := by decide

@[simp] theorem vnegSum_self (x : Vector) : vnegSum x x = x := by
  rcases x with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  simp [vnegSum,vneg,vadd,badd,bneg,negSum_idem_sc]

theorem vnegSum_comm (x y : Vector) : vnegSum x y = vnegSum y x := by
  rcases x with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  rcases y with ⟨⟨g,h,i⟩,⟨j,k,l⟩⟩
  simp only [vnegSum,vneg,vadd,badd,bneg,negSum_comm_sc]

@[simp] theorem vnegSum_inv (x y : Vector) : vnegSum x (vnegSum x y) = y := by
  rcases x with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  rcases y with ⟨⟨g,h,i⟩,⟨j,k,l⟩⟩
  simp [vnegSum,vneg,vadd,badd,bneg,negSum_inv_sc]

theorem vadd_assoc (x y z : Vector) : vadd (vadd x y) z = vadd x (vadd y z) := by
  simp only [vadd,badd,add_assoc_sc]

@[simp] theorem vadd_zero (x : Vector) : vadd x vzero = x := by
  rcases x with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  simp only [vadd,vzero,badd,bzero,add_zero_sc]

@[simp] theorem zero_vadd (x : Vector) : vadd vzero x = x := by
  rcases x with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  simp only [vadd,vzero,badd,bzero,zero_add_sc]

private theorem block_twist_self_sc : ∀ a b c : F₃, blockTwist (a,b,c) (a,b,c) = 0 := by native_decide
private theorem block_twist_comm_sc : ∀ a b c d e f : F₃,
    blockTwist (a,b,c) (d,e,f) = blockTwist (d,e,f) (a,b,c) := by native_decide
private theorem block_twist_cycle_sc : ∀ a b c d e f : F₃,
    blockTwist (a,b,c) (bnegSum (a,b,c) (d,e,f)) = blockTwist (a,b,c) (d,e,f) := by native_decide
private theorem block_twist_zero_sc : ∀ a b c : F₃, blockTwist bzero (a,b,c) = 0 := by native_decide

private theorem block_twist_self (x : Block) : blockTwist x x = 0 := block_twist_self_sc x.1 x.2.1 x.2.2
private theorem block_twist_comm (x y : Block) : blockTwist x y = blockTwist y x :=
  block_twist_comm_sc x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2
private theorem block_twist_cycle (x y : Block) : blockTwist x (bnegSum x y) = blockTwist x y :=
  block_twist_cycle_sc x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2
private theorem block_twist_zero (x : Block) : blockTwist bzero x = 0 := block_twist_zero_sc x.1 x.2.1 x.2.2

@[simp] theorem twist_self (x : Vector) : twist x x = 0 := by
  simp [twist,block_twist_self,add_zero_sc]

theorem twist_comm (x y : Vector) : twist x y = twist y x := by
  unfold twist
  rw [block_twist_comm x.1 y.1,block_twist_comm x.2 y.2]

theorem twist_cycle (x y : Vector) : twist x (vnegSum x y) = twist x y := by
  change blockTwist x.1 (bnegSum x.1 y.1) + blockTwist x.2 (bnegSum x.2 y.2) = _
  rw [block_twist_cycle,block_twist_cycle]
  rfl

@[simp] theorem twist_zero_left (x : Vector) : twist vzero x = 0 := by
  simp [twist,vzero,block_twist_zero,add_zero_sc]

private theorem label_self : ∀ a : F₃, 0-a-a-0 = a := by native_decide
private theorem label_comm : ∀ a b w : F₃, (0-a-b-w) = (0-b-a-w) := by native_decide
private theorem label_inv : ∀ a b w : F₃, (0-a-(0-a-b-w)-w) = b := by native_decide

@[simp] theorem pair_self (x : Point) : pair x x = x := by
  rcases x with ⟨x,a⟩
  simp [pair,label_self]

theorem pair_comm (x y : Point) : pair x y = pair y x := by
  simp [pair,vnegSum_comm,twist_comm x.1 y.1,label_comm]

@[simp] theorem pair_inv (x y : Point) : pair x (pair x y) = y := by
  rcases x with ⟨x,a⟩
  rcases y with ⟨y,b⟩
  simp [pair,twist_cycle,label_inv]

private theorem block_translate_sc : ∀ a b c d e f g h i : F₃,
    blockTwist (badd (a,b,c) (d,e,f)) (badd (a,b,c) (g,h,i)) =
      blockTwist (d,e,f) (g,h,i) + blockQuadratic (a,b,c) (d,e,f) + blockQuadratic (a,b,c) (g,h,i) +
        blockQuadratic (a,b,c) (bnegSum (d,e,f) (g,h,i)) := by
  native_decide

private theorem block_translate (a x y : Block) :
    blockTwist (badd a x) (badd a y) =
      blockTwist x y + blockQuadratic a x + blockQuadratic a y + blockQuadratic a (bnegSum x y) :=
  block_translate_sc a.1 a.2.1 a.2.2 x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2

private theorem merge_translate : ∀ a b c d e f g h : F₃,
    (a+b+c+d)+(e+f+g+h) = (a+e)+(b+f)+(c+g)+(d+h) := by native_decide

theorem twist_translate (a x y : Vector) : twist (vadd a x) (vadd a y) =
    twist x y + quadratic a x + quadratic a y + quadratic a (vnegSum x y) := by
  unfold twist quadratic
  rw [show (vadd a x).1 = badd a.1 x.1 from rfl, show (vadd a x).2 = badd a.2 x.2 from rfl,
    show (vadd a y).1 = badd a.1 y.1 from rfl, show (vadd a y).2 = badd a.2 y.2 from rfl,
    block_translate, block_translate]
  exact merge_translate ..

private theorem negSum_translate_sc : ∀ a x y : F₃,
    0-((a+x)+(a+y)) = a+(0-(x+y)) := by native_decide

theorem vnegSum_translate (a x y : Vector) :
    vnegSum (vadd a x) (vadd a y) = vadd a (vnegSum x y) := by
  simp only [vnegSum,vneg,vadd,badd,bneg,negSum_translate_sc]

def translate (a : Vector) (p : Point) : Point := (vadd a p.1,p.2-quadratic a p.1)

private theorem label_translate : ∀ l r t A B C : F₃,
    0-(l-A)-(r-B)-(t+A+B+C) = (0-l-r-t)-C := by native_decide

theorem translate_pair (a : Vector) (p q : Point) :
    pair (translate a p) (translate a q) = translate a (pair p q) := by
  simp [pair,translate,vnegSum_translate,twist_translate,label_translate]

@[simp] theorem pair_projection (p q : Point) : (pair p q).1 = vnegSum p.1 q.1 := rfl

private theorem block_associator_sc : ∀ a b c d e f g h i : F₃,
  blockTwist (a,b,c) (d,e,f) + blockTwist (badd (a,b,c) (d,e,f)) (g,h,i) -
    (blockTwist (d,e,f) (g,h,i) + blockTwist (a,b,c) (badd (d,e,f) (g,h,i))) =
      blockVolume (a,b,c) (d,e,f) (g,h,i) := by native_decide

private theorem block_associator (x y z : Block) :
    blockTwist x y + blockTwist (badd x y) z -
      (blockTwist y z + blockTwist x (badd y z)) = blockVolume x y z :=
  block_associator_sc x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2

private theorem group_delta : ∀ a b c d e f g h : F₃,
    (a+e)+(b+f)-((c+g)+(d+h)) = (a+b-(c+d)) + (e+f-(g+h)) := by native_decide

theorem twist_associator (x y z : Vector) :
    twist x y + twist (vadd x y) z -
      (twist y z + twist x (vadd y z)) = volume x y z := by
  simp only [twist,vadd,group_delta,block_associator,volume]

def basedSum (p q : Point) : Point := pair (vzero,0) (pair p q)

private theorem negNegSum_sc : ∀ x y : F₃, 0-(0-(x+y)) = x+y := by native_decide
private theorem based_label : ∀ a b t : F₃, 0-0-(0-a-b-t)-0 = a+b+t := by native_decide

theorem basedSum_formula (p q : Point) : basedSum p q =
    (vadd p.1 q.1,p.2+q.2+twist p.1 q.1) := by
  unfold basedSum pair
  rw [twist_zero_left,based_label]
  simp only [vnegSum,vneg,vadd,badd,bneg,vzero,bzero,zero_add_sc,negNegSum_sc]

private theorem label_assoc : ∀ a b c x y u v : F₃,
    a+b+x+c+y = a+(b+c+u)+v → x+y-(u+v) = 0 := by native_decide

theorem associativity_forces_volume_zero {p q r : Point}
    (assoc : basedSum (basedSum p q) r = basedSum p (basedSum q r)) :
    volume p.1 q.1 r.1 = 0 := by
  simp only [basedSum_formula] at assoc
  have labels := congrArg Prod.snd assoc
  rw [← twist_associator]
  exact label_assoc _ _ _ _ _ _ _ labels

theorem section_obstruction {inDirection : Vector → Prop} (zero : inDirection vzero)
    (subspace : ∀ x y, inDirection x → inDirection y → inDirection (vnegSum x y))
    (f : Vector → F₃) (zeroLabel : f vzero = 0)
    (closed : ∀ x y, inDirection x → inDirection y →
      pair (x,f x) (y,f y) = (vnegSum x y, f (vnegSum x y)))
    {x y z : Vector} (hx : inDirection x) (hy : inDirection y) (hz : inDirection z) :
    volume x y z = 0 := by
  have vadd_eq (a b : Vector) : vnegSum vzero (vnegSum a b) = vadd a b := by
    simp [vnegSum,vneg,vadd,badd,bneg,vzero,bzero,zero_add_sc,negNegSum_sc]
  have vadd_closed (a b : Vector) (ha : inDirection a) (hb : inDirection b) :
      inDirection (vadd a b) := by
    rw [← vadd_eq]
    exact subspace _ _ zero (subspace a b ha hb)
  have closes_sum (a b : Vector) (ha : inDirection a) (hb : inDirection b) :
      basedSum (a,f a) (b,f b) = (vadd a b,f (vadd a b)) := by
    unfold basedSum
    rw [closed a b ha hb, ← zeroLabel, closed _ _ zero (subspace a b ha hb), vadd_eq]
  apply associativity_forces_volume_zero (p := (x,f x)) (q := (y,f y)) (r := (z,f z))
  rw [closes_sum x y hx hy, closes_sum y z hy hz,
    closes_sum _ z (vadd_closed x y hx hy) hz, closes_sum x _ hx (vadd_closed y z hy hz), vadd_assoc]

private theorem label_shift : ∀ a b w c : F₃,
    0-(a+c)-(b+c)-w = (0-a-b-w)+c := by native_decide

def shift (c : F₃) (p : Point) : Point := (p.1,p.2+c)

theorem shift_pair (c : F₃) (p q : Point) :
    pair (shift c p) (shift c q) = shift c (pair p q) := by
  simp [shift,pair,label_shift]

private theorem shift_cancel : ∀ a b : F₃, (a-b)+b = a := by native_decide
private theorem shift_cancel_rev : ∀ a b : F₃, (a+b)-b = a := by native_decide
private theorem add_neg_self : ∀ a : F₃, a+(0-a) = 0 := by native_decide

/-- Sections need not label the base zero by zero. A constant shift makes
that normalization without changing any of the closure equations. -/
theorem section_obstruction_general {inDirection : Vector → Prop} (zero : inDirection vzero)
    (subspace : ∀ x y, inDirection x → inDirection y → inDirection (vnegSum x y))
    (f : Vector → F₃)
    (closed : ∀ x y, inDirection x → inDirection y →
      pair (x,f x) (y,f y) = (vnegSum x y, f (vnegSum x y)))
    {x y z : Vector} (hx : inDirection x) (hy : inDirection y) (hz : inDirection z) :
    volume x y z = 0 := by
  let normalized := fun v => f v + (0-f vzero)
  have hc (u v : Vector) (hu : inDirection u) (hv : inDirection v) :
      pair (u,normalized u) (v,normalized v) = (vnegSum u v,normalized (vnegSum u v)) := by
    change pair (shift (0-f vzero) (u,f u)) (shift (0-f vzero) (v,f v)) =
      shift (0-f vzero) (vnegSum u v, f (vnegSum u v))
    rw [shift_pair,closed _ _ hu hv]
  exact section_obstruction zero subspace normalized (add_neg_self _) hc hx hy hz

/-- A section over the translate `a + U` pulls back to a section over `U`
by the label shift induced by the quadratic translation term. -/
theorem affine_section_obstruction {inDirection : Vector → Prop} (a : Vector)
    (zero : inDirection vzero)
    (subspace : ∀ x y, inDirection x → inDirection y → inDirection (vnegSum x y))
    (f : Vector → F₃)
    (closed : ∀ x y, inDirection x → inDirection y →
      pair (vadd a x,f (vadd a x)) (vadd a y,f (vadd a y)) =
        (vadd a (vnegSum x y), f (vadd a (vnegSum x y))))
    {x y z : Vector} (hx : inDirection x) (hy : inDirection y) (hz : inDirection z) :
    volume x y z = 0 := by
  let base := fun x => f (vadd a x)+quadratic a x
  have tr (x : Vector) : translate a (x,base x) = (vadd a x,f (vadd a x)) := by
    simp [translate,base,shift_cancel_rev]
  have hc (u v : Vector) (hu : inDirection u) (hv : inDirection v) :
      pair (u,base u) (v,base v) = (vnegSum u v,base (vnegSum u v)) := by
    have eq := closed u v hu hv
    rw [← tr u, ← tr v, translate_pair, ← tr (vnegSum u v)] at eq
    have first := (pair_projection (u,base u) (v,base v))
    apply Prod.ext first
    have labels := congrArg Prod.snd eq
    simp only [translate,first,Prod.snd] at labels
    have cancel := congrArg (·+quadratic a (vnegSum u v)) labels
    simpa only [shift_cancel] using cancel
  exact section_obstruction_general zero subspace base hc hx hy hz

def blockDot (x y : Block) : F₃ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

def dot (x y : Vector) : F₃ := blockDot x.1 y.1 + blockDot x.2 y.2

private def e₁ : Block := (1,0,0)
private def e₂ : Block := (0,1,0)
private def e₃ : Block := (0,0,1)

private theorem bvol_zero_two : ∀ a b c : F₃, blockVolume bzero bzero (a,b,c) = 0 := by native_decide
private theorem bdot_zero_right : ∀ a b c : F₃, blockDot (a,b,c) bzero = 0 := by native_decide

private theorem dot_right_zero (x : Block) : blockDot x bzero = 0 := bdot_zero_right x.1 x.2.1 x.2.2

inductive VolumeWitness (a : Block) : Prop
  | mk (u v w : Block) : blockDot a u = 0 → blockDot a v = 0 →
    blockVolume u v w ≠ 0 → VolumeWitness a

private def blockPoints : List Block :=
  ([0,1,2] : List F₃).flatMap fun a => ([0,1,2] : List F₃).flatMap fun b =>
    ([0,1,2] : List F₃).map (fun c => ((a,b,c) : Block))

private def blockWitness (a : Block) : Bool := blockPoints.any (fun u => blockPoints.any (fun v =>
  (blockDot a u == 0) && (blockDot a v == 0) &&
  ([e₁,e₂,e₃] : List Block).any (fun w => blockVolume u v w != 0)))

private theorem blockWitness_holds : ∀ a b c : F₃, blockWitness (a,b,c) = true := by native_decide

private theorem find_block_witness (a : Block) : VolumeWitness a := by
  have result := blockWitness_holds a.1 a.2.1 a.2.2
  unfold blockWitness at result
  simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at result
  obtain ⟨u,_,v,_,⟨h1,h2⟩,w,_,h3⟩ := result
  exact .mk u v w h1 h2 h3

private theorem right_functional : ∀ a b c t : F₃, (a,b,c) ≠ bzero →
    blockPoints.any (fun z => blockDot (a,b,c) z == t) = true := by native_decide

private theorem functional_surj (a : Block) (ne : a ≠ bzero) (t : F₃) :
    ∃ z, blockDot a z = t := by
  have check := right_functional a.1 a.2.1 a.2.2 t ne
  obtain ⟨z,_,hits⟩ := List.any_eq_true.mp check
  exact ⟨z,beq_iff_eq.mp hits⟩

/-- The determinant sum is nonzero on the kernel of every linear functional.
We use three vectors supported in one block when possible. In the remaining
case only the third vector needs a correction in the other block. -/
theorem hyperplane_volume (a : Vector) : ∃ x y z : Vector,
    dot a x = 0 ∧ dot a y = 0 ∧ dot a z = 0 ∧ volume x y z ≠ 0 := by
  by_cases noRight : a.2 = bzero
  · refine ⟨(bzero,e₁),(bzero,e₂),(bzero,e₃),?_,?_,?_,?_⟩
    · rw [dot,dot_right_zero,noRight]; rfl
    · rw [dot,dot_right_zero,noRight]; rfl
    · rw [dot,dot_right_zero,noRight]; rfl
    · decide
  · obtain ⟨x,y,w,hx,hy,h⟩ := find_block_witness a.1
    obtain ⟨z,hz⟩ := functional_surj a.2 noRight (0-blockDot a.1 w)
    refine ⟨(x,bzero),(y,bzero),(w,z),?_,?_,?_,?_⟩
    · simp only [dot,dot_right_zero,hx,add_zero_sc]
    · simp only [dot,dot_right_zero,hy,add_zero_sc]
    · simp only [dot,hz,add_neg_self]
    · simp only [volume,bvol_zero_two z.1 z.2.1 z.2.2,add_zero_sc]
      exact h

private theorem blockDot_negSum_sc : ∀ a b c d e f g h i : F₃,
    blockDot (a,b,c) (bnegSum (d,e,f) (g,h,i)) =
     0-(blockDot (a,b,c) (d,e,f)+blockDot (a,b,c) (g,h,i)) := by native_decide

private theorem blockDot_negSum (a x y : Block) :
    blockDot a (bnegSum x y) = 0-(blockDot a x + blockDot a y) :=
  blockDot_negSum_sc a.1 a.2.1 a.2.2 x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2

private theorem combine_negSum : ∀ a b c d : F₃,
    (0-(a+b))+(0-(c+d)) = 0-((a+c)+(b+d)) := by native_decide

theorem dot_negSum (a x y : Vector) : dot a (vnegSum x y) = 0-(dot a x+dot a y) := by
  change blockDot a.1 (bnegSum x.1 y.1)+blockDot a.2 (bnegSum x.2 y.2) = _
  rw [blockDot_negSum,blockDot_negSum,combine_negSum]
  rfl

/-- No affine translate of a codimension-one subspace has a closed section. -/
theorem no_hyperplane_section (normal anchor : Vector) (f : Vector → F₃)
    (closed : ∀ x y, dot normal x = 0 → dot normal y = 0 →
      pair (vadd anchor x,f (vadd anchor x)) (vadd anchor y,f (vadd anchor y)) =
        (vadd anchor (vnegSum x y), f (vadd anchor (vnegSum x y)))) : False := by
  obtain ⟨x,y,z,hx,hy,hz,no⟩ := hyperplane_volume normal
  have zero : dot normal vzero = 0 := by simp [dot,vzero,dot_right_zero,add_zero_sc]
  have subspace (x y : Vector) (hx : dot normal x = 0) (hy : dot normal y = 0) :
      dot normal (vnegSum x y) = 0 := by
    simp only [dot_negSum,hx,hy,add_zero_sc,neg_zero_sc]
  exact no (affine_section_obstruction (inDirection := fun x => dot normal x = 0)
    anchor zero subspace f closed hx hy hz)

end SteinerCubic

#print axioms SteinerCubic.pair_inv
#print axioms SteinerCubic.translate_pair
#print axioms SteinerCubic.twist_associator
#print axioms SteinerCubic.section_obstruction
#print axioms SteinerCubic.affine_section_obstruction
#print axioms SteinerCubic.no_hyperplane_section
