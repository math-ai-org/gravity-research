module
public import Gravity.TorusCharacters
public import Gravity.HarmonicJets

/-! Real probes in the same Fourier coordinates as the canonical
variables. The zero mode and each pair of opposite frequencies
separate continuous densities, even after H⁶ normalization. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockProbe
open TorusParseval (K Torus volume48)
open TorusModes
open HarmonicJets (Vec Index)
open MeasureTheory Filter Set Topology


open TorusCharacters UnitAddTorus
def probe (k : K) (z : Torus) :=
  (factor 6 (k,0))⁻¹ * (real k z - imag k z)

def test (j : K × Index) (z : Torus) : Vec :=
  probe j.1 z • Pi.single j.2 1

theorem separate {f : Torus → ℝ} (c : Continuous f)
    (h : ∀ k, (∫ z, probe k z * f z ∂volume48) = 0) : ∀ z, f z = 0 := by
  have wave (k : K) :
      (∫ z, real k z * f z ∂volume48) = ∫ z, imag k z * f z ∂volume48 := by
    have l := h k
    unfold probe at l
    simp_rw [mul_assoc,sub_mul] at l
    rw [integral_const_mul,integral_sub (f := fun z => real k z * f z) (g := fun z => imag k z * f z)
      (TorusCoefficients.integrable ⟨_,(real k).continuous.mul c⟩)
      (TorusCoefficients.integrable ⟨_,(imag k).continuous.mul c⟩)] at l
    exact sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left (inv_ne_zero (pos _ _).ne'))
  apply separateWaves c
  intro k
  have a := wave k
  have b := wave (-k)
  have e (z : Torus) : real (-k) z = real k z := by simp [real,mFourier_neg]
  have d (z : Torus) : imag (-k) z = -imag k z := by simp [imag,mFourier_neg]
  simp_rw [e,d,neg_mul,integral_neg] at b
  constructor <;> linarith

end Gravity.ClockProbe
