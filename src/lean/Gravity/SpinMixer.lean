module
public import Gravity.SpinMotion

noncomputable section
@[expose] public section
namespace Gravity.SpinMixer
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

variable {σ : Type} [Fintype σ]

open SpinMotion

abbrev Doubled (σ : Type) := Row (Bool × σ)
def side (b : Bool) : Doubled σ →L[ℝ] Row σ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 fun j => z (b,j)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def pack : (Row σ × Row σ) →L[ℝ] Doubled σ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 fun j => if j.1 then x.2 j.2 else x.1 j.2
    map_add' x y := PiLp.ext fun ⟨b,j⟩ => by cases b <;> rfl
    map_smul' x y := PiLp.ext fun ⟨b,j⟩ => by cases b <;> rfl }

theorem first (x y : Row σ) : side false (pack (x,y)) = x := rfl
theorem second (x y : Row σ) : side true (pack (x,y)) = y := rfl

theorem split (z : Doubled σ) : pack (side false z,side true z) = z :=
  PiLp.ext fun ⟨b,j⟩ => by cases b <;> rfl

theorem inner (x y u v : Row σ) :
    ⟪pack (x,y),pack (u,v)⟫ = ⟪x,u⟫ + ⟪y,v⟫ := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_bool,add_comm,
    PiLp.inner_apply,PiLp.inner_apply]
  rfl

theorem add (x y u v : Row σ) :
    omega (pack (x,y)) (pack (u,v)) = omega x u + omega y v := by
  rw [omega,inner,Complex.add_im,mul_add,omega,omega]

def mix : Doubled σ →L[ℝ] Doubled σ := pack.comp
  (ContinuousLinearMap.prod (SpinStandard.scale 1 • (side false + side true))
    (SpinStandard.scale 1 • (side false - side true)))

theorem mixer (x y : Row σ) : mix (pack (x,y)) =
    pack (SpinStandard.scale 1 • (x+y),SpinStandard.scale 1 • (x-y)) := rfl

theorem half : SpinStandard.scale 1 * SpinStandard.scale 1 = 1/2 := by
  rw [← sq,SpinStandard.scale,Real.sq_sqrt (by positivity)]
  norm_num

theorem twice (z : Doubled σ) : mix (mix z) = z := by
  obtain ⟨x,y,h⟩ : ∃ x y, z = pack (x,y) := ⟨_,_,(split z).symm⟩
  rw [h,mixer,mixer,← smul_add,← smul_sub,smul_smul,smul_smul,half,
    show x+y+(x-y) = (2:ℝ) • x by rw [two_smul];abel,
    show x+y-(x-y) = (2:ℝ) • y by rw [two_smul];abel]
  norm_num [smul_smul]

def hadamard : Linear (Bool × σ) where
  run := mix
  back := mix
  left := twice
  right := twice
  form z w := by
    obtain ⟨x,y,h⟩ : ∃ x y, z = pack (x,y) := ⟨_,_,(split z).symm⟩
    obtain ⟨u,v,k⟩ : ∃ u v, w = pack (u,v) := ⟨_,_,(split w).symm⟩
    rw [h,k,mixer,mixer,omega,omega,inner,inner]
    have e (x y : Row σ) :
        ⟪SpinStandard.scale 1 • x,SpinStandard.scale 1 • y⟫ = (1/2:ℂ) * ⟪x,y⟫ := by
      rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,
        Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,half]
      norm_num
    rw [e,e,inner_add_left,inner_sub_left,inner_add_right,inner_add_right,
      inner_sub_right,inner_sub_right]
    congr 2
    ring

def reverse (z : Doubled σ) := pack (side true z,side false z)

theorem conjugated (x y : Row σ) : mix (pack (x,-y)) = reverse (mix (pack (x,y))) := by
  rw [mixer,mixer,reverse,first,second,sub_neg_eq_add,sub_eq_add_neg]

end Gravity.SpinMixer
