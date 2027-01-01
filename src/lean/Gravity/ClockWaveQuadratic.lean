module
public import Gravity.ClockWaveDensity

/-! Extract the quadratic Hamiltonian as a limit of the measured
density. The constant offset is retained since it can change the
zeroth-order term in the transverse equation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Waves
open Filter Topology Set MeasureTheory
open scoped ContDiff
variable {A Z b c U : ℝ} {Ω : Set X} {f : X → ℝ}
  {h p l k s w : ℝ}

abbrev Energy := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

def second (A Z b c u : ℝ) : Energy :=
  fun h p l k s w =>
    A * p^2 / 8 + Z * s^2 / 2 - 4*b*h*k - 2*b*l^2 - c*w^2 - u*h^2

def expands (E Q : Energy) :=
  ∀ h p l k s w, Tendsto
    (fun t : ℝ => (E (t*h) (t*p) (t*l) (t*k) (t*s) (t*w) - E 0 0 0 0 0 0) / t^2)
    (𝓝[≠] 0) (𝓝 (Q h p l k s w))

theorem scalarOrigin : frameMom 0 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [frameMom]

theorem quadraticLimit (op : IsOpen Ω) (zero : 0 ∈ Ω)
    (law : ∀ v ∈ Ω, f v = f 0 + kinetic A Z v) :
    expands (energy f b c U) (second A Z b c (f 0 + U)) := by
  intro h p l k s w
  have r : radius 0 = 1 := by norm_num [radius]
  have t : ContinuousAt (fun t : ℝ => radius (t*h)) 0 := by unfold radius; fun_prop
  have v : radius (0*h) ≠ 0 := by simp [r]
  have e : ContinuousAt (fun t : ℝ => frameMom (t*h) (t*p) (t*s)) 0 := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp only [frameMom] <;>
      first | exact continuousAt_const | fun_prop (disch := simpa using v)
  let F := fun t : ℝ => (A*p^2/8 + Z*s^2/2) / radius (t*h) - 4*b*h*k - 2*b*l^2 -
    c*radius (t*h)*w^2 - (f 0+U)*h^2
  have a : ContinuousAt F 0 := by unfold F; fun_prop (disch := exact v)
  have val : F 0 = second A Z b c (f 0 + U) h p l k s w := by simp [F,r,second]
  rw [← val]
  apply (a.tendsto.mono_left nhdsWithin_le_nhds).congr'
  have g : frameMom (0*h) (0*p) (0*s) ∈ Ω := by simpa [scalarOrigin] using zero
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e (op.mem_nhds g)),
    mem_nhdsWithin_of_mem_nhds (t.eventually_ne v),self_mem_nhdsWithin] with y m z n
  have nz : y ≠ 0 := n
  rw [reduction law m z,reduction law (scalarOrigin.symm ▸ zero) (by simp [r])]
  unfold F
  have h' : radius (y*h) = 1 - y^2*h^2 := by unfold radius;ring
  rw [r,h']
  change radius (y*h) ≠ 0 at z
  rw [h'] at z
  field_simp
  ring

end Gravity.ClockKinetic.Waves
