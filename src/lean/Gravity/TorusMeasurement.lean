module
public import Gravity.SpinMeasurement
public import Gravity.TorusLimit
public import Gravity.TorusGradient

/-! Physical output matrix elements for the compact Fourier chart.
The zero frequency and the reference state matter for divisibility. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusMeasurement
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open SpinSymmetry SpinLogical SpinRotation SpinMeasurement SpinRows SpinContinuum
open TorusModes TorusScheme TorusLimit TorusGradient SpinRealization SpinChart Filter
open scoped ComplexInnerProductSpace ComplexConjugate Topology ContDiff

variable {m : ℕ}

def zeroModes (hm : 0 < m) : Fin 11 ≃ {j : low m // j.val.1 = 0} where
  toFun i := ⟨⟨(0,i),by
    have e : wave (0,i) = 0 := PiLp.ext fun j => by simp [wave]
    change ‖wave (0,i)‖ < 2 * (m:ℝ)
    rw [e,norm_zero]
    positivity⟩,rfl⟩
  invFun j := j.val.val.2
  left_inv _ := rfl
  right_inv j := Subtype.ext (Subtype.ext (Prod.ext j.property.symm rfl))

theorem dimension (hm : 0 < m) : ∃ a : ℕ, Fintype.card (Sites m) = 2*a + 12 := by
  have h := Fintype.card_le_of_injective ((Subtype.val : {j : low m // j.val.1 = 0} → low m) ∘
    zeroModes hm) (Subtype.val_injective.comp (zeroModes hm).injective)
  rw [Fintype.card_fin] at h
  simp only [Sites,SpinAtlas.Sites,SpinStretch.Slots,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
  exact ⟨2 * Fintype.card (low m) + Coding.extra m - 5,by omega⟩

variable {α E : Type} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem traceBound (x : Register α E) (v : E) (w : Row α)
    (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (a b : α) :
    ‖traceEntry x x a b - w a * conj (w b)‖ ≤ 2 * ‖x - product w v‖ := by
  let y := product w v
  have hy : ‖y‖ = 1 := by rw [show y = product w v from rfl,productNorm,hw,hv,one_mul]
  have e : traceEntry y y a b = w a * conj (w b) := by
    change ⟪w b • v,w a • v⟫ = _
    rw [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
    simp [mul_comm]
  have eq : traceEntry x x a b - traceEntry y y a b =
      ⟪(x-y) b,x a⟫ + ⟪y b,(x-y) a⟫ := by
    simp only [traceEntry,PiLp.sub_apply,inner_sub_left,inner_sub_right]
    abel
  rw [← e,eq,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((PiLp.norm_apply_le x a).trans_eq hx)).trans (PiLp.norm_apply_le _ _))
  · exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((PiLp.norm_apply_le y b).trans_eq hy)).trans (PiLp.norm_apply_le _ _))


open TorusLegendre Realization
variable {s : ℕ} {C : Coefficients}

/-- A single unitary for each padded measurement alphabet and copy
number. The output is computed directly on the evolved spin vector.
Normalization and orthogonality are needed only at the measured points. -/
def Logical (D : Apparatus s C m) :=
  ∀ (α : Type) [Fintype α] (b : ℕ), Fintype.card α = 2^b →
  ∀ u : Row α, ‖u‖ = 1 → ∀ ψ : Modes m → Row α,
    (∀ x ∈ domain (system s C) s m, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ ψ z) →
  ∃ A : Slab → ℝ, ∀ J : ℕ, 0 < J → 3*b ≤ rows m * J →
    ∃ r : ℕ, ∃ R : Many (Sites m) (rows m * J) ≃ₗᵢ[ℂ] Register α (Rest r),
    ∃ U : Many (Sites m) (rows m * J) ≃ₗᵢ[ℂ] Many (Sites m) (rows m * J),
    ∀ T Z, Trajectory (chart m) (domain (system s C) s m) (restricted (resolution s C) m) Z T →
    ∀ t, t ∈ T.closed → ‖ψ (Z t)‖ = 1 → ⟪u,ψ (Z t)⟫ = 0 →
    let v := SpinCopy.state D.o (rows m) J D.f (row (chart m) (Z 0)) t
    ∀ a b : α, ‖traceEntry (R (U v)) (R (U v)) a b - ψ (Z t) a * conj (ψ (Z t) b)‖ ≤
        A T / Real.sqrt (rows m * J : ℕ)

theorem logical (hm : 0 < m) (D : Apparatus s C m) : Logical D := by
  intro α _ b labels u hu ψ obs
  obtain ⟨a,ha⟩ := dimension hm
  have hd : 2 ≤ Fintype.card (Sites m) := by omega
  have even : 2 ∣ Fintype.card (Sites m) := ⟨a+6,by omega⟩
  obtain ⟨F,A,h⟩ := apparatus D (rowPos m) (atlas m).smooth (compact _ _ _)
    (regular _ _ _) (smooth _ _ _) hd even labels u hu ψ obs
  refine ⟨fun T => 2*A T,fun J hj large => ?_⟩
  obtain ⟨r,R,U,tr,e⟩ := h J hj large
  refine ⟨r,R,U,fun T Z path t ht hw orth => ?_⟩
  let v := input D.ho (rows m) J D.f (row (chart m) (Z 0)) t
  have hv : ‖v‖ = 1 := by
    have unit := chartUnit (chart m) (regular _ _ _ _ (path 0
      T.zero).1)
    exact (SpinWave.isometry (SpinFourier.generatorSkew (SpinRows.hermitian D.ho _)
      D.f D.hf _) t _).trans (normalized unit _)
  let Y := read D.ho (rows m * J) F u hu
  dsimp only
  intro i j
  change ‖traceEntry (R (U v)) (R (U v)) i j - _‖ ≤ _
  rw [tr,mul_div_assoc]
  exact (traceBound (Y v) v _ ((Y.norm_map _).trans hv) hv hw i j).trans
    (mul_le_mul_of_nonneg_left (e T Z path t ht hw orth) (by norm_num))

end Gravity.TorusMeasurement
