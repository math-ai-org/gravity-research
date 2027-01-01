module
public import Gravity.ClockReadingIntegral

/-! The actual normal bracket equals the spatial generator on local
sections of the connected momentum domain. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Reading
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O : Set Patch}
  {N M : Patch → ℝ} {P Q R : Patch → X} {x : Patch}

namespace Chart
variable {c : Chart B} (d : c.Reads J H O) (hx : x ∈ O)

include d hx

theorem bracketClosure (p : ContDiff ℝ ∞ P) (h : P x ∈ c.fiber x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
      ∀ᶠ t in 𝓝 0, ∀ N M, test V N → test V M →
        normal J H (c.b t) P N M = shiftValue P ((c.g t).shift N M) := by
  obtain ⟨U,u,k⟩ := closes d hx p h
  have m : Continuous (fun s : ℝ × Patch => (c.b s.1 s.2,P s.2)) :=
    c.continuous.prodMk (p.continuous.comp continuous_snd)
  obtain ⟨T,a,W,b,f⟩ := mem_nhds_prod_iff.mp
    (m.continuousAt (x := (0,x)) (c.opened.mem_nhds h))
  obtain ⟨V,e,o,i⟩ := mem_nhds_iff.mp (inter_mem (inter_mem u b) (d.openSet.mem_nhds hx))
  refine ⟨V,o,i,fun y hy => (e hy).2,?_⟩
  filter_upwards [a,k] with t ht eq
  intro N M n l
  have w (y) (hy : y ∈ V) : ContDiffAt ℝ ∞ (Function.uncurry H) (c.b t y,P y) :=
    d.smooth.contDiffAt (c.opened.mem_nhds (f (a := (t,y)) ⟨ht,(e hy).1.2⟩))
  have r : V ⊆ U := fun _ hy => (e hy).1.1
  have z := eq N M (restrict r n) (restrict r l)
  unfold defect at z
  rw [separate (c.smooth t) p w n l ((c.g t).smoothShift n.1 l.1)
    ((c.g t).compactShift n.2.1 M)] at z
  exact sub_eq_zero.mp z

end Chart

def fixed (g : Geometry) (t : ℝ) (N M : Patch → ℝ) (x : Patch) :=
  Geometry.encode (g.cov ((1+t) • Y N M) x)
    (∑ i, g.u x i * ((1+t) • Y N M) i x)

theorem fixedShift (g : Geometry) (t : ℝ) {V : Set Patch} (n : test V N) (m : test V M) :
    fixed g t N M = (1+t) • g.shift N M := by
  have e (i j : I) (x : Patch) :
      g.cov ((1+t) • Y N M) x i j = (1+t)*g.cov (Y N M) x i j := by
    have a := ((regularY n m i).1.differentiable (by simp) x).hasFDerivAt.const_smul (1+t)
    rw [Geometry.cov,Geometry.cov,Pi.smul_apply,partialD,a.fderiv]
    simp only [Pi.smul_apply,smul_eq_mul,partialD,
      Finset.mul_sum,mul_sub]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  ext x i
  fin_cases i <;> simp [fixed,Geometry.shift,Geometry.encode,e,Finset.mul_sum,mul_left_comm]
    <;> ring

theorem fixedValue (g : Geometry) (t : ℝ) {V : Set Patch} (n : test V N) (m : test V M) :
    shiftValue P (fixed g t N M) = (1+t)*shiftValue P (g.shift N M) := by
  rw [fixedShift g t n m,shiftValue,shiftValue,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp [Finset.mul_sum,mul_left_comm]

end Reading
end Gravity.ClockRecursion
