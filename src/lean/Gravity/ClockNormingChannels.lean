module
public import Gravity.ClockRowFunctional

/-! One finite set of modes controls all row directions, all times
and the full unit ball at this cutoff. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBall
open Filter Set Topology
open scoped ContDiff
open Matrix ClockBoson SpinRows SpinWave SpinFourier ClockSymbol ClockPackets
open ClockQuadratureTime

variable {σ ι A P : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  (W : Device σ ι P) (p : A → P) {a b : ℝ}

variable [DecidableEq A]

theorem channels (hab : a ≤ b) (hp : Summable fun i => ‖p i‖)
    (K : W.K = range (series p))
    (C G : P →ₗ[ℝ] Test ι) (c : W.C = C) (g : W.G = G) :
    ∃ s : Finset A, tested W (fun i : ↥s => p i) a b := by
  let θ := fun x : ↥(Icc a b) × ↥(ball A) => (x.1.val,series p x.2)
  have k : Continuous θ :=
    (continuous_subtypeVal.comp continuous_fst).prodMk ((cont p hp).comp continuous_snd)
  let d := Prod.map (id : ↥(Icc a b) → ↥(Icc a b))
    (fun v : Finset A × ↥(ball A) => trim v.1 v.2)
  have dr : DenseRange d := denseRange_id.prodMap dense
  obtain ⟨t,ht⟩ := control W θ k d dr (⟨a,left_mem_Icc.mpr hab⟩,∅,origin A)
  let s := t.biUnion fun i => i.2.1
  refine ⟨s,Or.inr ?_⟩
  intro u hu z v hv
  rw [K] at hu
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨i,hi,h⟩ := ht z (⟨v,hv⟩,x)
  have sub : i.2.1 ⊆ s := fun j hj => Finset.mem_biUnion.mpr ⟨i,hi,hj⟩
  let w := trim i.2.1 i.2.2
  let r := fun j : ↥s => w.val j
  have l : (∑ j, r j ^ 2) ≤ 1 := by
    exact (Finset.sum_attach s (fun j => w.val j ^ 2)).trans_le (w.property s)
  have sum (F : P →ₗ[ℝ] Test ι) :
      F (series p w) = ∑ j, r j • F (p j.val) := by
    rw [show series p w = ∑ j : ↥s, r j • p j.val from finite p sub i.2.2]
    simp only [map_sum,map_smul]
  refine ⟨r,l,i.1.val,i.1.property,h.trans_eq ?_⟩
  have cc : W.C (series p w) = ∑ j, r j • W.C (p j.val) := by rw [c]; exact sum C
  have gg : W.G (series p w) = ∑ j, r j • W.G (p j.val) := by rw [g]; exact sum G
  exact congrArg (fun a : ℂ => 2 * ‖a‖) (projectMode W (p := fun j : ↥s => p j.val)
    cc gg i.1.val z)

end Gravity.ClockBall
