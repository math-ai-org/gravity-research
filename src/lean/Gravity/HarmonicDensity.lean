module
public import Gravity.HarmonicSymbol

/-! The full first-derivative density in a Lorentz orthonormal frame
at a point. The frame change is constant when taking first derivatives,
so the background connection can be nonzero. -/
noncomputable section
@[expose] public section
namespace Gravity.HarmonicDensity
open HarmonicJets HarmonicSymbol

abbrev Data := Three × Vec
abbrev Value := Two × ℝ
abbrev Form := Data →ₗ[ℝ] ℝ
abbrev Bilinear := Data →ₗ[ℝ] Form

def jet (a b c : Index) : Form where
  toFun z := z.1 a b c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def field (a : Index) : Form where
  toFun z := z.2 a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def connection (a b c : Index) : Form :=
  (1/2 : ℝ) • (jet b a c + jet c a b - jet a b c)

def clock (a : Index) : Form := ∑ b, sign b • connection a b b
def trace (a : Index) : Form := ∑ b, sign b • connection b a b

def product (p q : Form) : Bilinear where
  toFun z := p z • q
  map_add' _ _ := by rw [map_add,add_smul]
  map_smul' _ _ := by rw [map_smul,smul_assoc]; rfl

def curvature : Bilinear :=
  ∑ a, ∑ c, ∑ d, (sign a * sign c * sign d) • product (connection c a d) (connection d a c)

def gauge : Bilinear := ∑ a, sign a •
  (product (clock a) (trace a) + (1/2:ℝ) • product (clock a) (clock a))

def scalar : Bilinear := ∑ a, sign a • product (field a) (field a)

def form (B v : ℝ) : Bilinear := v • (B • (curvature - gauge) - (1/2:ℝ) • scalar)

def density (B v : ℝ) (z : Data) := form B v z z

def direction (x : Vec) : Value →ₗ[ℝ] Data where
  toFun y := (fun a i j => x a * y.1 i j,fun a => x a * y.2)
  map_add' h k := by
    apply Prod.ext
    · funext a i j; exact mul_add _ _ _
    · funext a; exact mul_add _ _ _
  map_smul' a h := by
    apply Prod.ext
    · funext i j k; exact mul_left_comm _ _ _
    · funext i; exact mul_left_comm _ _ _

theorem gamma (x : Vec) (y : Value) (a b c : Index) :
    connection a b c (direction x y) = HarmonicSymbol.gamma x y.1 a b c := by
  change (1/2:ℝ) * (x b * y.1 a c + x c * y.1 a b - x a * y.1 b c) = _
  unfold HarmonicSymbol.gamma
  ring

theorem evaluate (B v : ℝ) (x : Vec) (y : Value) :
    density B v (direction x y) = HarmonicSymbol.density B v x y.1 y.2 := by
  have a : curvature (direction x y) (direction x y) = HarmonicSymbol.connection x y.1 := by
    simp only [curvature,LinearMap.sum_apply,LinearMap.smul_apply,product,
      LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,gamma,HarmonicSymbol.connection,total,mul_assoc]
  have b : gauge (direction x y) (direction x y) = HarmonicSymbol.gauge x y.1 := by
    simp only [gauge,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,product,
      LinearMap.coe_mk,AddHom.coe_mk,clock,trace,smul_eq_mul,gamma,HarmonicSymbol.gauge,
      HarmonicSymbol.clock,HarmonicSymbol.contracted]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have c : scalar (direction x y) (direction x y) = squared (fun a => x a*y.2) := by
    simp only [scalar,LinearMap.sum_apply,LinearMap.smul_apply,product,
      LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,squared,← sq]
    rfl
  simp only [density,form,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,a,b,c,
    HarmonicSymbol.density]
  ring

def cross (B v : ℝ) (x : Vec) (z : Data) : Value →ₗ[ℝ] ℝ :=
  ((form B v z) + (form B v).flip z).comp (direction x)

theorem split (B v : ℝ) (x : Vec) (z : Data) (u : Value) :
    density B v (z + direction x u) =
      density B v z + cross B v x z u + HarmonicSymbol.density B v x u.1 u.2 := by
  rw [← evaluate B v x u]
  simp only [density,cross,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.flip_apply,map_add]
  ring

def Sym (u : Value) := ∀ i j, u.1 i j = u.1 j i

theorem derivative (B v : ℝ) (x : Vec) (z : Data) {u w : Value}
    (hu : Sym u) (hw : Sym w) :
    HasDerivAt (fun t : ℝ => density B v (z + direction x (u + t • w)))
      (cross B v x z w + dual (momentum B v x u.1 u.2) w.1 w.2) 0 := by
  have lin : HasDerivAt (fun t : ℝ => u + t • w) w 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add u
  have d := (cross B v x z).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 lin
  simp only [split]
  exact (d.const_add (density B v z)).add (HarmonicSymbol.derivative B v x u.1 w.1 u.2 w.2 hu hw)


/-- The covariant representative of the momentum. Both indices
are raised with the frame metric in the contraction with a variation. -/
def dyad (i j : Index) : Value :=
  (fun a b => if i = a ∧ j = b then 1 else 0,0)

def coefficient (p : Value →ₗ[ℝ] ℝ) (i j : Index) :=
  (p (dyad i j) + p (dyad j i)) / 2

def represent (p : Value →ₗ[ℝ] ℝ) : Value :=
  (fun i j => sign i * sign j * coefficient p i j, p (0,1))

theorem representSym (p : Value →ₗ[ℝ] ℝ) : Sym (represent p) := by
  intro i j
  unfold represent coefficient
  dsimp only
  ring

theorem resolution (w : Value) :
    (∑ i, ∑ j, w.1 i j • dyad i j) + w.2 • ((0,1):Value) = w := by
  apply Prod.ext
  · funext a b
    simp [Prod.fst_sum,Finset.sum_apply,dyad,ite_and]
  · simp [Prod.snd_sum,dyad]

theorem duality (p : Value →ₗ[ℝ] ℝ) {w : Value} (hw : Sym w) :
    dual (represent p) w.1 w.2 = p w := by
  have e := congrArg p (resolution w)
  simp only [map_add,map_sum,map_smul,smul_eq_mul] at e
  have rev : (∑ i, ∑ j, w.1 i j * p (dyad j i)) = ∑ i, ∑ j, w.1 i j * p (dyad i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hw i j]
  refine Eq.trans ?_ e
  unfold dual represent HarmonicSymbol.contraction
  dsimp only
  rw [mul_comm (p (0,1))]
  congr 1
  let A := ∑ i, ∑ j, w.1 i j * p (dyad i j)
  have avg : A = (A + ∑ i, ∑ j, w.1 i j * p (dyad j i)) / 2 := by rw [rev]; unfold A; ring
  change _ = A
  rw [avg]
  unfold A
  simp only [← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have k : sign i * sign j * (sign i * sign j) = 1 := by
    rw [mul_mul_mul_comm,signature,signature,one_mul]
  rw [← mul_assoc, k,one_mul,coefficient]
  ring

def offset (B v : ℝ) (x : Vec) (z : Data) := represent (cross B v x z)

def canonical (B v : ℝ) (x : Vec) (z : Data) (u : Value) :=
  offset B v x z + momentum B v x u.1 u.2

theorem read (B v : ℝ) (x : Vec) (z : Data) {u w : Value} (hu : Sym u) (hw : Sym w) :
    HasDerivAt (fun t : ℝ => density B v (z + direction x (u + t • w)))
      (dual (canonical B v x z u) w.1 w.2) 0 := by
  apply (derivative B v x z hu hw).congr_deriv
  rw [← duality (cross B v x z) hw]
  simp only [canonical,offset,dual,HarmonicSymbol.contraction,Prod.fst_add,Prod.snd_add,
    Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  ring

theorem allVelocities {B v : ℝ} {x : Vec} (z : Data) (coupling : B ≠ 0)
    (vol : 0 < v) (time : squared x < 0) {p : Value} (sym : Sym p) :
    ∃! u : Value, Sym u ∧ canonical B v x z u = p := by
  let o := offset B v x z
  obtain ⟨left,right⟩ := inverse coupling vol time o
  refine ⟨HarmonicSymbol.velocity B v x o p,
    ⟨inverseSymmetric _ _ _ _ _ (representSym _) sym,right _⟩,?_⟩
  rintro ⟨h,u⟩ ⟨_,eq⟩
  rw [← eq]
  exact (left h u).symm

theorem symmetric (B v : ℝ) (x : Vec) (u w : Value) :
    dual (momentum B v x u.1 u.2) w.1 w.2 = dual (momentum B v x w.1 w.2) u.1 u.2 := by
  have e : HarmonicSymbol.contraction u.1 w.1 = HarmonicSymbol.contraction w.1 u.1 := by
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [pairing,pairing,e]
  ring

theorem offShell (B v : ℝ) (x : Vec) (z : Data) {u : Value} (hu : Sym u) :
    density B v (z + direction x u) =
      dual (momentum B v x u.1 u.2) u.1 u.2 / 2 +
      dual (offset B v x z) u.1 u.2 + density B v z := by
  rw [split,offset,duality _ hu,pairing,HarmonicSymbol.principal B v x u.1 u.2 hu]
  ring

theorem solve {B v : ℝ} {x : Vec} (z : Data) (coupling : B ≠ 0)
    (vol : 0 < v) (time : squared x < 0) {p : Value} (sym : Sym p) {u : Value} (hu : Sym u) :
    canonical B v x z u = p ↔ u = HarmonicSymbol.velocity B v x (offset B v x z) p := by
  have h := allVelocities z coupling vol time sym
  have e := (inverse coupling vol time (offset B v x z)).2 p
  exact ⟨fun eq => h.unique ⟨hu,eq⟩ ⟨inverseSymmetric _ _ _ _ _ (representSym _) sym,e⟩,
    fun eq => eq.symm ▸ (show canonical B v x z _ = p from e)⟩
end Gravity.HarmonicDensity
