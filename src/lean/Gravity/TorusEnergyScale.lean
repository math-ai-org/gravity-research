module
public import Gravity.TorusEnergyCurrent

/-! Both the source and the energy are homogeneous of degree two
in the wave and its gradient, with the metric held fixed. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusEnergyScale
open TorusPartial TorusSpacetime TorusCarrier TorusEnergyCurrent TorusPositive
open TorusCoordinates (Mat)
open HarmonicJets (Index)
open scoped Matrix

theorem energyScale (M : Mat) (r : ℝ) (v : State) :
    energy M (r • v) = r^2 * energy M v := by
  simp only [energy,flux,Prod.smul_fst,Prod.smul_snd,Matrix.mulVec_smul,smul_dotProduct,
    dotProduct_smul,Pi.smul_apply,smul_eq_mul]
  ring

variable (X : Field) (p : Event) (r : ℝ) (v : State)

theorem forceScale : force X p (r • v) = r * force X p v := by
  simp only [force,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_neg,Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)

theorem firstScale (i j : Index) : first X p (r • v) i j = r * first X p v i j := by
  simp only [TorusCarrier.first,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lowerScale (i : Index) : lower X p (r • v) i = r^2 * lower X p v i := by
  simp only [lower,firstScale,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
    mul_add,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · ring

theorem sourceScale : source X p (r • v) = r^2 * source X p v := by
  simp only [source,firstScale,lowerScale,forceScale,Prod.smul_fst,Prod.smul_snd,
    Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,Pi.smul_apply,smul_eq_mul]
  have a (x y : ℝ) : r * x * (r * y) = r^2 * (x * y) := by ring
  have b (x y z : ℝ) : x * (r * (r * y) + r^2 * z) = r^2 * (x * (y+z)) := by ring
  have c (x y : ℝ) : x * (r^2 * y) = r^2 * (x*y) := by ring
  simp only [a,b,c,← Finset.mul_sum]
  ring

theorem energyZero (M : Mat) : energy M 0 = 0 := by
  simpa using energyScale M 0 0

theorem sourceZero : source X p 0 = 0 := by
  simpa using sourceScale X p 0 0

end Gravity.TorusEnergyScale
