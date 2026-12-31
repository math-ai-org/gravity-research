module
public import Gravity.GraphProtocol
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! An integer stencil around a positive matrix. Keep a small
isotropic reserve, approximate the remaining rank-one terms and
spend the reserve on the exact symmetric error. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphDirections
open GraphLog Matrix Filter Set
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

abbrev Z := Fin 3 → ℤ
abbrev Space := Mat (Fin 3)
abbrev V := Fin 3 → ℝ
def real (v : Z) : V := fun i => v i
def outer (v : Z) : Space := vecMulVec (real v) (real v)

theorem margin {M : Space} (h : M.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ (M - δ • (1 : Space)).PosSemidef := by
  let F : ℝ × V → ℝ := fun p => p.2 ⬝ᵥ (M - p.1 • (1 : Space)) *ᵥ p.2
  have c : Continuous F := by
    simp only [F,dotProduct,mulVec]
    fun_prop
  have s : ({0} : Set ℝ) ×ˢ Metric.sphere (0:V) 1 ⊆ {p | 0 < F p} := by
    rintro ⟨t,x⟩ ⟨rfl : t = 0,hx⟩
    have a : x ≠ 0 := by intro e; simp [e] at hx
    simpa [F] using h.dotProduct_mulVec_pos a
  obtain ⟨u,v,o,_,i,j,k⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_lt continuous_const c) s
  have e : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ u := mem_nhdsWithin_of_mem_nhds (o.mem_nhds (i rfl))
  obtain ⟨δ,p,d⟩ := (eventually_mem_nhdsWithin.and e).exists
  refine ⟨δ,p,PosSemidef.of_dotProduct_mulVec_nonneg
    (h.1.sub (isHermitian_one.smul (isSelfAdjoint_iff.mpr (star_trivial δ)))) ?_⟩
  intro x
  by_cases a : x = 0
  · simp [a]
  let r := ‖x‖⁻¹
  have b : 0 < r := inv_pos.mpr (norm_pos_iff.mpr a)
  have z : r • x ∈ Metric.sphere (0:V) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg b.le,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr a)]
  have w : 0 < F (δ,r • x) := k ⟨d,j z⟩
  simp only [F,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at w
  rw [star_trivial]
  exact (pos_of_mul_pos_right (pos_of_mul_pos_right w b.le) b.le).le

def base : Fin 9 → Z :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0], ![1,-1,0], ![1,0,1],
    ![1,0,-1], ![0,1,1], ![0,1,-1]]

def adjust (δ : ℝ) (M : Space) : Fin 9 → ℝ :=
  ![M 0 0 - 3*δ/4,M 1 1 - 3*δ/4,M 2 2 - 3*δ/4,
    3*δ/16 + M 0 1/2,3*δ/16 - M 0 1/2,
    3*δ/16 + M 0 2/2,3*δ/16 - M 0 2/2,
    3*δ/16 + M 1 2/2,3*δ/16 - M 1 2/2]

theorem adjustSmooth (δ : ℝ) (k : Fin 9) :
    ContDiff ℝ ∞ (fun M => adjust δ M k) := by
  have e (M : Space) (i j : Fin 3) : M i j = GraphLog.entry i j M := rfl
  fin_cases k <;> simp [adjust,e] <;> fun_prop

theorem reserve {δ : ℝ} (p : 0 < δ) (k : Fin 9) :
    0 < adjust δ (δ • 1) k := by
  fin_cases k <;> norm_num [adjust,Matrix.one_apply] <;> linarith

set_option maxHeartbeats 800000 in
theorem correct (δ : ℝ) {M : Space} (h : M.IsSymm) :
    ∑ k, adjust δ M k • outer (base k) = M := by
  ext i j
  rw [Matrix.sum_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ,base,adjust,outer,vecMulVec_apply,real,h.apply 0 1,h.apply 0 2,h.apply 1 2] <;> ring

def grid (n : ℕ) (v : V) : Z := fun i => ⌊(n:ℝ) * v i⌋

theorem approx (v : V) (i : Fin 3) :
    Tendsto (fun n : ℕ => real (grid n v) i / n) atTop (𝓝 (v i)) := by
  have t : Tendsto (fun n : ℕ => v i - 1 / (n:ℝ)) atTop (𝓝 (v i)) := by
    simpa using (tendsto_const_nhds (x := v i)).sub tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have e : 0 < (n : ℝ) := by positivity
    rw [le_div_iff₀ e,sub_mul,div_mul_cancel₀ _ e.ne']
    unfold real grid
    linarith [Int.lt_floor_add_one ((n:ℝ)*v i)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (show 0 < (n:ℝ) by positivity),mul_comm]
    exact Int.floor_le _


def sample {m : ℕ} (v : Fin m → V) (n : ℕ) : Space :=
  ∑ i, ((n : ℝ)^2)⁻¹ • outer (grid n (v i))

theorem symmSample {m : ℕ} (v : Fin m → V) (n : ℕ) : (sample v n).IsSymm := by
  ext i j
  simp only [sample,transpose_apply,Matrix.sum_apply,Matrix.smul_apply,outer,vecMulVec_apply]
  apply Finset.sum_congr rfl
  intros; congr 1; rw [mul_comm]

theorem sampleLimit {m : ℕ} (v : Fin m → V) :
    Tendsto (sample v) atTop (𝓝 (∑ i, vecMulVec (v i) (star (v i)))) := by
  let f (n : ℕ) (i j : Fin 3) := sample v n i j
  have a : Tendsto f atTop (𝓝 (fun i j => (∑ k, vecMulVec (v k) (star (v k))) i j)) := by
    refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr fun j => ?_)
    simp only [f,sample,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,outer,vecMulVec_apply,star_trivial]
    apply tendsto_finsetSum
    intro k _
    convert (approx (v k) i).mul (approx (v k) j) using 1
    funext n
    rw [div_eq_mul_inv,div_eq_mul_inv,← inv_pow]; ring
  exact ((Matrix.ofLinearEquiv ℝ (α := ℝ) (m := Fin 3) (n := Fin 3)).toContinuousLinearEquiv.continuous.tendsto _).comp a

theorem localWeights {M : Space} (h : M.PosDef) :
    ∃ (δ : ℝ) (m : ℕ) (v : Fin m → V) (n : ℕ), 0 < n ∧
      ∀ k, 0 < adjust δ (M - sample v n) k := by
  obtain ⟨δ,p,e⟩ := margin h
  obtain ⟨m,v,u⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp e
  have a : Tendsto (fun n => M - sample v n) atTop (𝓝 (δ • 1)) := by
    simpa only [← u,sub_sub_cancel] using! (tendsto_const_nhds (x := M)).sub (sampleLimit v)
  have c : ∀ᶠ n in atTop, ∀ k, 0 < adjust δ (M - sample v n) k :=
    eventually_all.mpr fun k => a.eventually
      ((adjustSmooth δ k).continuous.continuousAt (lt_mem_nhds (reserve p k)))
  obtain ⟨n,b,t⟩ := ((eventually_gt_atTop 0).and c).exists
  exact ⟨δ,m,v,n,b,t⟩
end Gravity.GraphDirections
