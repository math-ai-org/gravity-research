module
public import Gravity.ClockPoisson

/-! Off-constraint displacement. Pair the symmetric momentum with twice
the covariant derivative of the shift covector. The scalar term is the
momentum times the directional derivative of the field. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

theorem matched {Ω : Set X} (op : IsOpen Ω) {f : X → ℝ} {b c A Z : ℝ}
    (balance : b*A = -2*c*Z) (law : ∀ z ∈ Ω, f z = f 0 + kinetic A Z z)
    {x : X} (hx : x ∈ Ω) :
    (∀ i j, R f b 0 i j x = 2*(b*A)*x (slot i j)) ∧
      2*c*V f x = -(b*A) * x 6 := by
  have eq : f =ᶠ[𝓝 x] fun z => f 0 + kinetic A Z z := by
    filter_upwards [op.mem_nhds hx] with z hz using law z hz
  have d := eq.fderiv_eq (𝕜 := ℝ)
  rw [((kineticDiff A Z x).1.hasFDerivAt.const_add (f 0)).fderiv] at d
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R,trK,K,d,(kineticDiff A Z x).2,axis,trP,slot,Pi.single_apply] <;> ring
  norm_num [V,d,(kineticDiff A Z x).2,axis,trP,Pi.single_apply]
  rw [balance]
  ring

namespace Chart
variable (q : Chart)

def spatial (φ : Patch → ℝ) (Y : I → Patch → ℝ) (x : Patch) :=
  q.density x * (2 * (∑ i, ∑ j, q.tensor i j x *
    (partialD j (Y i) x - ∑ k, q.gamma k i j x * Y k x)) +
    q.mom x 6 * ∑ i, q.raised φ x i * Y i x)

theorem gradFrame {x : Patch} {g : Metric} {φ : Patch → ℝ} (geom : q.geometric g φ x) (i : I) :
    ∑ k, q.frame i k x * q.grad x k = q.raised φ x i := by
  simp only [geom.2.2.2.2.2,raised,upper,Matrix.of_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem shiftPoint {Ω : Set X} (op : IsOpen Ω) {f : X → ℝ} {b c A Z : ℝ}
    (balance : b*A = -2*c*Z) (law : ∀ z ∈ Ω, f z = f 0 + kinetic A Z z)
    {x : Patch} (hx : q.mom x ∈ Ω) {g : Metric} {φ : Patch → ℝ} (geom : q.geometric g φ x)
    (W : I → Patch → ℝ) :
    (∑ i, ((∑ j, q.flux f b 0 i j x * partialD j (W i) x) - q.drift f b c 0 i x * W i x)) =
      (b*A) * q.spatial φ W x := by
  obtain ⟨r,v⟩ := matched op balance law hx
  have fl (i j : I) : q.flux f b 0 i j x = 2*(b*A)*q.density x*q.tensor i j x := by
    simp only [flux,tensor,r,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have d (i : I) : q.drift f b c 0 i x = 2*(b*A)*q.density x*
      (∑ j, ∑ k, q.gamma i j k x * q.tensor j k x) - b*A*q.density x*q.mom x 6*q.raised φ x i := by
    rw [drift,← q.gradFrame geom]
    simp only [zero_mul,zero_add,v,fl,Finset.mul_sum]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [fl,d,spatial,mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [q.gammaTerm (fun i j => q.tensor i j x) (fun k => W k x)]
  simp only [mul_assoc,← Finset.mul_sum]
  ring

theorem offShell {Ω : Set X} (op : IsOpen Ω) {f : X → ℝ} {b c A Z : ℝ}
    (balance : b*A = -2*c*Z) (law : ∀ z ∈ Ω, f z = f 0 + kinetic A Z z)
    {g : Metric} {φ : Patch → ℝ} (geom : ∀ x ∈ q.patch, q.geometric g φ x)
    (mom : ∀ x ∈ q.patch, q.mom x ∈ Ω) (z : Patch → ℝ)
    {N M : Patch → ℝ} (n : test q.patch N) (m : test q.patch M) :
    q.poisson f b c 0 z N M = b*A * ∫ x, q.spatial φ (Y N M) x := by
  rw [poisson,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [q.lower,q.lower,rateFormula z n m x (q.symFlux f b 0 x)]
  by_cases h : x ∈ q.patch
  · exact q.shiftPoint op balance law (mom x h) (geom x h) _
  have out (i : I) : Y N M i =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [n.2.2 x h,m.2.2 x h] with t ht mt
    simp [Y,lapsePair,ht,mt]
  simp [spatial,partialD,fun i => (out i).self_of_nhds,fun i => (out i).fderiv_eq (𝕜 := ℝ)]

end Chart
end Gravity.ClockKinetic
