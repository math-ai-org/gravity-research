module
public import Gravity.SpinSymmetry
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! A fixed logical output on the original spins. We include any padding
in the output alphabet. The partial trace is evaluated on matrix units,
so the identity also holds for mixed states. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinLogical
open SpinSymmetry SpinRows Module
open scoped ComplexInnerProductSpace

abbrev Register (α E : Type) := PiLp 2 (fun _ : α => E)
abbrev Rest (r : ℕ) := Row (Fin r)

variable {α E F : Type} [Fintype α]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def lift (L : E →ₗᵢ[ℂ] F) : Register α E →ₗᵢ[ℂ] Register α F where
  toFun x := WithLp.toLp 2 fun i => L (x i)
  map_add' := by intros; exact PiLp.ext fun _ => map_add L _ _
  map_smul' := by intros; exact PiLp.ext fun _ => map_smul L _ _
  norm_map' := by
    intro x
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    simp

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

def matchRank (h : finrank ℂ E = finrank ℂ F) : E ≃ₗᵢ[ℂ] F :=
  (stdOrthonormalBasis ℂ E).repr.trans
    ((stdOrthonormalBasis ℂ F).reindex (finCongr h.symm)).repr.symm

def includeRest {r : ℕ} (h : finrank ℂ E ≤ r) : E →ₗᵢ[ℂ] Rest r :=
  let d := r - finrank ℂ E
  let V := WithLp 2 (E × Rest d)
  let L : E →ₗᵢ[ℂ] V := {
    toFun := fun x => WithLp.toLp 2 (x,0)
    map_add' := by intro x y; exact congrArg (WithLp.toLp 2) (Prod.ext rfl (zero_add (0 : Rest d)).symm)
    map_smul' := by intro c x; exact congrArg (WithLp.toLp 2) (Prod.ext rfl (smul_zero c : c • (0 : Rest d) = _).symm)
    norm_map' := by
      intro x
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖WithLp.toLp 2 (x,(0 : Rest d))‖ ^ 2 = _
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp }
  have eq : finrank ℂ V = finrank ℂ (Rest r) := by
    rw [(WithLp.linearEquiv 2 ℂ (E × Rest d)).finrank_eq,finrank_prod,
      finrank_euclideanSpace,finrank_euclideanSpace,Fintype.card_fin,Fintype.card_fin]
    exact Nat.add_sub_of_le h
  (matchRank eq).toLinearIsometry.comp L

theorem size (α : Type) [Fintype α] (r : ℕ) :
    finrank ℂ (Register α (Rest r)) = Fintype.card α * r := by
  rw [(PiLp.continuousLinearEquiv 2 ℂ (fun _ : α => Rest r)).toLinearEquiv.finrank_eq,
    finrank_pi_fintype]
  simp [finrank_euclideanSpace,Rest,Row]

theorem implement {S : Submodule ℂ E} {r : ℕ}
    (D : E ≃ₗᵢ[ℂ] Register α (Rest r)) (L : S →ₗᵢ[ℂ] Rest r)
    (V : S →ₗᵢ[ℂ] Register α S) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ x : S, D (U x) = lift L (V x) := by
  let A : S →ₗᵢ[ℂ] E := D.symm.toLinearIsometry.comp ((lift L).comp V)
  refine ⟨A.extend.toLinearIsometryEquiv rfl,fun x => ?_⟩
  change D (A.extend x) = _
  rw [LinearIsometry.extend_apply]
  exact D.apply_symm_apply _

variable {σ : Type} [Fintype σ] {N b : ℕ}

/-- The factorization D and the embedding L are independent even of the
chosen readout. Only U depends on the isometry V. -/
theorem factor (hd : 2 ≤ Fintype.card σ) (even : 2 ∣ Fintype.card σ)
    (labels : Fintype.card α = 2^b) (large : 3*b ≤ N) :
    ∃ r : ℕ, ∃ D : Many σ N ≃ₗᵢ[ℂ] Register α (Rest r),
    ∃ L : sector σ N →ₗᵢ[ℂ] Rest r,
    ∀ V : sector σ N →ₗᵢ[ℂ] Register α (sector σ N),
      ∃ U : Many σ N ≃ₗᵢ[ℂ] Many σ N, ∀ x : sector σ N,
        D (U x) = lift L (V x) := by
  have div : 2^b ∣ finrank ℂ (Many σ N) := by
    rw [finrank_euclideanSpace,Fintype.card_fun,Fintype.card_fin]
    exact (pow_dvd_pow 2 (show b ≤ N by omega)).trans (pow_dvd_pow_of_dvd even N)
  obtain ⟨r,hr⟩ := div
  have bound := capacity hd b large
  rw [hr] at bound
  have small : finrank ℂ (sector σ N) ≤ r := Nat.le_of_mul_le_mul_left bound (pow_pos (by decide) b)
  let L := includeRest (E := sector σ N) small
  let D : Many σ N ≃ₗᵢ[ℂ] Register α (Rest r) :=
    matchRank (by rw [size,labels,hr])
  exact ⟨r,D,L,implement D L⟩

omit [FiniteDimensional ℂ E] in
def traceEntry (x y : Register α E) (a b : α) : ℂ := ⟪y b, x a⟫

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem traceLift (L : E →ₗᵢ[ℂ] F) (x y : Register α E) :
    traceEntry (lift L x) (lift L y) = traceEntry x y :=
  funext fun _ => funext fun _ => L.inner_map_map _ _

/-- Equality for every matrix unit |x⟩⟨y| on the support of the preparation. -/
theorem reduced (hd : 2 ≤ Fintype.card σ) (even : 2 ∣ Fintype.card σ)
    (labels : Fintype.card α = 2^b) (large : 3*b ≤ N)
    (V : sector σ N →ₗᵢ[ℂ] Register α (sector σ N)) :
    ∃ r : ℕ, ∃ D : Many σ N ≃ₗᵢ[ℂ] Register α (Rest r),
    ∃ U : Many σ N ≃ₗᵢ[ℂ] Many σ N, ∀ x y : sector σ N,
      traceEntry (D (U x)) (D (U y)) = traceEntry (V x) (V y) := by
  obtain ⟨r,D,L,h⟩ := factor hd even labels large
  obtain ⟨U,e⟩ := h V
  exact ⟨r,D,U,fun x y => by rw [e,e,traceLift]⟩

end Gravity.SpinLogical
