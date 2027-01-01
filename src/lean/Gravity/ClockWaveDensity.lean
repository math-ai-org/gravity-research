module
public import Gravity.ClockWaveCurvature

/-! The normal-frame momenta for the one-dimensional restriction of
the measured Hamiltonian. The two scale factors are 1+h and 1−h. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Waves
open Filter Topology Set MeasureTheory
open scoped ContDiff
variable {A Z b c U : ℝ} {Ω : Set X} {f : X → ℝ}
  {h p l k s w : ℝ}

def radius (h : ℝ) := (1+h)*(1-h)

def frameMom (h p s : ℝ) : X :=
  ![0,(1+h)*p/(4*radius h),-(1-h)*p/(4*radius h),0,0,0,s/radius h]

theorem canonicalPair (r : radius h ≠ 0) (v t : ℝ) :
    2 * radius h * (frameMom h p s 1 * (v/(1+h)) + frameMom h p s 2 * (-v/(1-h))) +
      radius h * frameMom h p s 6 * t = p*v + s*t := by
  have a : 1+h ≠ 0 := left_ne_zero_of_mul r
  have d : 1-h ≠ 0 := right_ne_zero_of_mul r
  simp [frameMom]
  field_simp
  ring

theorem frameValue (r : radius h ≠ 0) :
    radius h * kinetic A Z (frameMom h p s) = (A * p^2 / 8 + Z * s^2 / 2) / radius h := by
  simp [kinetic,frameMom,trP]
  field_simp
  ring

def energy (f : X → ℝ) (b c U h p l k s w : ℝ) :=
  radius h * (f (frameMom h p s) + U +
    Jet.potential b c 0 (cometric (1+h) (1-h)) (plane (1+h) (1-h) l (-l) k (-k) w))

theorem reduction (law : ∀ v ∈ Ω, f v = f 0 + kinetic A Z v)
    (m : frameMom h p s ∈ Ω) (r : radius h ≠ 0) :
    energy f b c U h p l k s w =
      radius h * (f 0 + U) + (A * p^2 / 8 + Z * s^2 / 2) / radius h -
      4*b*h*k - 2*b*l^2 - c * radius h * w^2 := by
  unfold energy
  rw [law _ m,mul_add,mul_add,mul_add,frameValue r]
  have a : 1+h ≠ 0 := left_ne_zero_of_mul r
  have d : 1-h ≠ 0 := right_ne_zero_of_mul r
  unfold radius
  rw [planeValue a d]
  ring

theorem positive (e : |h| < 1) : 0 < radius h := by
  obtain ⟨a,d⟩ := abs_lt.mp e
  exact mul_pos (by linarith) (by linarith)

end Gravity.ClockKinetic.Waves
