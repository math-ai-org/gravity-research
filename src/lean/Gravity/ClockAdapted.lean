module
public import Gravity.ClockCoordinates

/-! Express the original Hermitian operators in a basis starting at
the initial row. The Lie constants and the real symbols do not change. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockDecode
open Set Filter Topology ClockBoson SpinRows SpinWave SpinFourier ClockSymbol ClockPackets
open scoped ComplexConjugate ComplexInnerProductSpace
variable {σ P : Type} [Fintype σ] [DecidableEq σ]
  [TopologicalSpace P]
open SpinChart SpinSymbol SpinRealization
variable {τ V : Type} [Fintype τ] [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  {C : Chart V τ n} {R : Set V} {H : V → ℝ}
  (D : SpinContinuum.Device C R H) (A : Device σ (Fin D.m) P)

theorem adapted {q : Row τ} (hq : ‖q‖ = 1)
    (dim : Fintype.card τ = Fintype.card σ + 1) :
    ∃ U : Row τ ≃ₗᵢ[ℂ] ClockPackets.One σ, U q = ClockPackets.reference := by
  let s : Set (Option σ) := {none}
  let v := fun _ : Option σ => q
  have size : Module.finrank ℂ (Row τ) = Fintype.card (Option σ) := by
    simp [Row,dim]
  have ortho : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have eq : i = j := Subtype.ext ((show i.val = none from i.property).trans
      (show j.val = none from j.property).symm)
    rw [ite_eq_left eq]
    change ⟪q,q⟫ = 1
    simp [inner_self_eq_norm_sq_to_K,hq]
  obtain ⟨b,hb⟩ := ortho.exists_orthonormalBasis_extension_of_card_eq size
  have e : b none = q := hb _ rfl
  exact ⟨b.repr,by rw [← e,b.repr_self]; rfl⟩

variable (U : Row τ ≃ₗᵢ[ℂ] ClockPackets.One σ) {ι : Type} [Fintype ι]

def rotate (o : ι → Op (Row τ)) (i : ι) := U.conjStarAlgEquiv (o i)

omit [Fintype ι] [DecidableEq σ] in
theorem hermitian {o : ι → Op (Row τ)} (ho : ∀ i, IsSelfAdjoint (o i)) (i : ι) :
    IsSelfAdjoint (rotate U o i) := by
  rw [IsSelfAdjoint,rotate,← map_star,show star (o i) = o i from ho i]

omit [DecidableEq σ] in
theorem rotatedLaw {o : ι → Op (Row τ)} {c : ι → ι → ι → ℝ}
    (law : LieLaw o 1 c) : LieLaw (rotate U o) 1 c := by
  intro p i
  have h := law p i
  rw [one_smul] at h ⊢
  have e := congrArg U.conjStarAlgEquiv h
  simp only [map_sub,map_mul,map_sum,← Complex.coe_smul (c p i _),map_smul] at e
  simpa only [rotate,Complex.coe_smul] using e

omit [Fintype ι] in
theorem center (o : ι → Op (Row τ)) {q : Row τ} (hq : U q = ClockPackets.reference) :
    centerPoint (rotate U o) = SpinCopy.coordinates o q := by
  funext i
  simp only [centerPoint,SpinCopy.coordinates,rotate,expect,← hq,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.inner_map_map]

end Gravity.ClockDecode
