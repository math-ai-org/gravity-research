module
public import Gravity.ClockCCR

/-! The pair creation series and its exact lowering identity. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def particles : Module.End ℂ (Vec σ) := ∑ i, (up i).comp (down i)

def combine (Z : Matrix σ σ ℂ) (i : σ) (w : σ → Vec σ) := ∑ j, Z i j • w j

def pair (Z : Matrix σ σ ℂ) : Module.End ℂ (Vec σ) :=
  (2:ℂ)⁻¹ • ∑ i, ∑ j, Z i j • (up i).comp (up j)

theorem particlesApply (v : Vec σ) : particles v = ∑ i, up i (down i v) := by
  simp [particles, LinearMap.sum_apply]

theorem occupation (v : Vec σ) {r : ℝ} (h : particles v = (r:ℂ) • v) :
    ∑ i, ‖down i v‖^2 = r * ‖v‖^2 := by
  have e : ⟪particles v,v⟫ = ∑ i, ⟪down i v,down i v⟫ := by
    rw [particlesApply, sum_inner]
    exact Finset.sum_congr rfl fun i _ => adjoint i _ _
  rw [h, bra, conj_ofReal] at e
  simp only [inner_self_eq_norm_sq_to_K] at e
  norm_cast at e
  apply ofReal_injective
  rw [ofReal_mul]
  exact e.symm

theorem increase (i : σ) (v : Vec σ) :
    particles (up i v) = up i (particles v) + up i v := by
  rw [particlesApply, particlesApply, map_sum]
  simp only [ccr, map_add, apply_ite (up _), map_zero, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact congrArg (· + up i v) (Finset.sum_congr rfl fun j _ => upComm j i _)

theorem pairApply (Z : Matrix σ σ ℂ) (v : Vec σ) :
    pair Z v = (2:ℂ)⁻¹ • ∑ i, ∑ j, Z i j • up i (up j v) := by
  change (2:ℂ)⁻¹ • (∑ i, ∑ j, Z i j • (up i).comp (up j)) v = _
  simp [LinearMap.sum_apply]

theorem pairGrade (Z : Matrix σ σ ℂ) (v : Vec σ) {r : ℂ} (h : particles v = r • v) :
    particles (pair Z v) = (r+2) • pair Z v := by
  have e (i j : σ) : particles (up i (up j v)) = (r+2) • up i (up j v) := by
    rw [increase, increase, h, map_smul, map_add, map_smul, add_smul, two_smul]
    abel
  rw [pairApply, map_smul, smul_comm (r+2)]
  simp only [map_sum, map_smul, e, Finset.smul_sum, smul_comm (r+2) (Z _ _)]

theorem commutePair (Z : Matrix σ σ ℂ) (i : σ) (v : Vec σ) :
    pair Z (up i v) = up i (pair Z v) := by
  rw [pairApply, pairApply]
  simp only [map_smul, map_sum]
  have e (a b : σ) : up a (up b (up i v)) = up i (up a (up b v)) := by
    rw [upComm b i, upComm a i]
  simp only [e]

theorem lowerPair {Z : Matrix σ σ ℂ} (h : Zᵀ = Z) (i : σ) (v : Vec σ) :
    down i (pair Z v) = pair Z (down i v) + combine Z i (fun j => up j v) := by
  have e (a b : σ) :
      down i (up a (up b v)) = up a (up b (down i v)) +
        (if i = b then (1:ℂ) else 0) • up a v + (if i = a then (1:ℂ) else 0) • up b v := by
    rw [ccr, ccr, map_add, map_smul]
  have sym (a : σ) : Z a i = Z i a := congrFun (congrFun h i) a
  have half (w : Vec σ) : (2:ℂ)⁻¹ • (w+w) = w := by
    rw [← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  rw [pairApply, pairApply]
  have q : (∑ a, ∑ b, if i = a then Z a b • up b v else (0 : Vec σ)) =
      ∑ b, Z i b • up b v := by rw [Finset.sum_comm]; simp
  simp only [map_smul, map_sum, e, smul_add, Finset.sum_add_distrib, ite_smul, one_smul,
    zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, combine, q, sym]
  rw [add_assoc, ← smul_add, half]

end Gravity.ClockBoson
