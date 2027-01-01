module
public import Gravity.ClockEulerHamiltonian

/-! Compact configuration variations and the support of their jets. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)
variable {f d : Patch → Site} {x : Patch} {p : Site}
variable (a : Honest f) (b : Honest d) (h : (metric (f x).1).PosDef)
variable {N : Patch → ℝ} (n : smooth N)
variable {η : Patch → ℝ} {O : Set Patch} (k : test O η) (w : X)

def probe (η : Patch → ℝ) (w : X) := derivatives (fun x => η x • w)

theorem vanishing {F : Patch → ℝ} (u : smooth F) (e : ∀ᶠ y in 𝓝 x, F y = 0) (i : I) :
    D i F x = 0 := by
  rw [D_eq i u,partialD]
  have v : F =ᶠ[𝓝 x] fun _ => (0:ℝ) := e
  rw [v.fderiv_eq]
  simp

include k
theorem probeGenuine : Honest (probe η w) :=
  genuine (k.1.smul contDiff_const)

theorem probeZero (hx : x ∉ tsupport η) : probe η w x = 0 := by
  have e : ∀ᶠ y in 𝓝 x, η y = 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have z (j i) : D i (field j (fun y => η y • w)) x = 0 := by
    change D i (fun y => (η y • w) j) x = 0
    rw [basisD]
    simp [vanishing k.1 e]
  have r (j i l) : D l (D i (field j (fun y => η y • w))) x = 0 := by
    change D l (D i (fun y => (η y • w) j)) x = 0
    have t : ∀ᶠ y in 𝓝 x, D i η y = 0 := by
      filter_upwards [eventually_eventually_nhds.mpr e] with y hy using vanishing k.1 hy i
    rw [basisD,map_smul]
    simp [vanishing (regularD i k.1) t]
  ext <;> simp only [probe,derivatives,e.self_of_nhds,zero_smul,z,r,Prod.fst_zero,Prod.snd_zero,
    Pi.zero_apply]

theorem supported (hx : x ∈ tsupport η) : x ∈ O := by
  by_contra u
  exact notMem_tsupport_iff_eventuallyEq.mpr (k.2.2 x u) hx

omit k in
theorem zeroBoundary (e : d x = 0) (j : I) :
    surface f d N j x = 0 ∧ flow f d N j x = 0 := by
  simp [surface,boundary,strain,flow,dΓ,tau,dM,delta,e]

omit k in
theorem integratedDiv {W : I → Patch → ℝ}
    (s : ∀ i, smooth (W i)) (c : ∀ i, HasCompactSupport (W i)) :
    Integrable (div W) ∧ (∫ x, div W x) = 0 := by
  have u (i) : Integrable (partialD i (W i)) :=
    (Jet.pd (s i) i).continuous.integrable_of_hasCompactSupport ((c i).fderiv_apply ℝ (dir i))
  refine ⟨integrable_finsetSum _ fun i _ => u i,?_⟩
  unfold div
  rw [integral_finsetSum _ (fun i _ => u i)]
  apply Finset.sum_eq_zero
  intro i _
  simpa [partialD] using Jet.green (f := fun _ => (1:ℝ)) contDiff_const (s i) (c i) i

end Gravity.ClockRecursion.Space
