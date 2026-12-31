module
public import Gravity.TorusBasis

/-! Express the original frame contractions with the mixed-index
connection. The scalar and the gauge vector use the same flat form. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusFrameDensity
open HarmonicJets (Index Vec η sign)
open HarmonicDensity TorusConnection TorusBasis TorusPalatini
open TorusCoordinates (Mat)
open scoped Matrix

def derivatives (z : Data) (i : Index) : Mat := Matrix.of (z.1 i)
def mixed (z : Data) := gamma flat (derivatives z)

theorem signSquare (a : Index) : sign a * sign a = 1 := by
  by_cases h : a = 0 <;> simp [sign,h]

theorem value (z : Data) (i a j : Index) :
    mixed z i a j = sign a * HarmonicDensity.connection a i j z := by
  rw [mixed,TorusConnection.gamma,flatInv,Matrix.mul_apply]
  simp [flat,η,lower,derivatives,HarmonicDensity.connection,jet]
  left
  ring

theorem tr (z : Data) (i : Index) : (mixed z i).trace = HarmonicDensity.trace i z := by
  simp only [Matrix.trace,Matrix.diag_apply,value,HarmonicDensity.trace,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem vector (z : Data) (a : Index) :
    contracted flat (mixed z) a = sign a * HarmonicDensity.clock a z := by
  rw [contractedPair flatSym,diagonal]
  simp only [value,HarmonicDensity.clock,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem first (z : Data) : curvature z z = TorusPalatini.first flat (mixed z) (mixed z) := by
  rw [TorusPalatini.first,diagonal]
  simp only [curvature,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,value,HarmonicDensity.product,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,
    smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem flatPair (u v : Vec) : u ⬝ᵥ flat *ᵥ v = ∑ i, sign i * u i * v i := by
  simp only [dotProduct,Matrix.mulVec,flat,Matrix.of_apply,η]
  simp
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem gauge (z : Data) :
    let c := contracted flat (mixed z)
    HarmonicDensity.gauge z z = TorusPalatini.second flat (mixed z) (mixed z) +
      c ⬝ᵥ flat *ᵥ c / 2 := by
  dsimp only
  rw [lowerTrace flatSym,flatPair,Finset.sum_div,← Finset.sum_add_distrib]
  simp only [HarmonicDensity.gauge,HarmonicDensity.product,LinearMap.sum_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,vector,tr]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination -(sign i * HarmonicDensity.clock i z ^ 2 / 2) * signSquare i

theorem scalar (z : Data) : HarmonicDensity.scalar z z = z.2 ⬝ᵥ flat *ᵥ z.2 := by
  rw [flatPair]
  simp only [HarmonicDensity.scalar,HarmonicDensity.product,field,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,mul_assoc]

def coordinate (B v : ℝ) (G K : Mat) (C : Tensor) (w : Vec) :=
  let c := contracted K C
  v * (B * (quad K C C - c ⬝ᵥ G *ᵥ c / 2) - w ⬝ᵥ K *ᵥ w / 2)

theorem density (B v : ℝ) (z : Data) :
    HarmonicDensity.density B v z = coordinate B v flat flat (mixed z) z.2 := by
  simp only [HarmonicDensity.density,form,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,
    first,gauge,scalar,coordinate,quad]
  ring


theorem basis {e : TorusCoordinates.Tetrad} {G : Mat} {A : Tensor}
    (h : TorusCoordinates.Orthonormal e G) (s : TorusPivot.Symmetric G) (a : TorusConnection.Sym A)
    (B : ℝ) (z : Data) (w : Vec) (d : derivatives z = pull e A) (f : z.2 = e.E *ᵥ w) :
    HarmonicDensity.density B |e.R.det| z =
      coordinate B (TorusDensitized.vol G) G G⁻¹ (TorusConnection.gamma G A) w := by
  rw [density,mixed,d,TorusBasis.connection h s a,f,coordinate,coordinate,TorusBasis.quadratic h s,
    TorusBasis.scalar h,show TorusDensitized.vol G = |e.R.det| from TorusCoordinates.volumeLaw e h]
  dsimp only
  rw [TorusBasis.norm h s]
end Gravity.TorusFrameDensity
