module
public import Gravity.ClockTangentWeights
public import Gravity.ClockTangentStability

/-! Compare the actual derivative of the restricted Hamiltonian to the
continuum flux at any even order. The Hamiltonian itself is held fixed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTangent
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail TorusTaylor Filter Set LegendreFlow
open scoped Topology ContDiff
variable (s : ℕ) (C : Coefficients) {U : ℝ → Phase} {T : Slab} {Z : ∀ m, ℝ → Modes m}
open TorusLimit Realization SpinRealization ClockHamilton
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile] {m : ℕ}
open TorusGraph TorusPrincipal TorusConstitutive TorusRows TorusLinear SpatialEnergy
variable {n p : ℕ} {F : ℝ → Blocks} {L : ℝ → Lower} {t : ℝ}

def allowance (s r : ℕ) := r + 2*s + 2

theorem budget (r : ℕ) (hm : 0 < m) :
    cost r m * cost s m ^ 2 * cost s m ≤ cost (allowance s r) m ^ 2 := by
  have h₁ : 1 ≤ constant * m := one_le_mul_of_one_le_of_one_le
    (by unfold constant; have := TorusGradient.unitPos; linarith) (by exact_mod_cast hm)
  unfold cost allowance
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ h₁ (by omega)

theorem atOrder (r : ℕ) (hm : 0 < m) {z : Modes m} {u v : Phase}
    (hz : z ∈ domain (system s C) s m) (x : Modes m)
    (law : ∀ w, symplectic s v w = TorusTaylor.hessian s C u (filtered s m x) w)
    (small : cost (allowance s r) m ^ 2 *
      ‖TorusTaylor.hessian s C (filtered s m z) - TorusTaylor.hessian s C u‖ ≤ 1) :
    ‖embed r m (fderiv ℝ (vector (restricted (resolution s C) m)) z x) -
      embed r m (project s m (TorusModes.filter m v))‖ ≤ ‖embed r m x‖ := by
  let d := project s m (TorusModes.filter m v)
  let y := fderiv ℝ (vector (restricted (resolution s C) m)) z x
  have ed : embed s m d = TorusModes.filter m v := (partialSum _ _ _).trans (support m v)
  have bound := restrictedDiff s C hz x law
  rw [← ed,← map_sub] at bound
  rw [← map_sub]
  let D := ‖TorusTaylor.hessian s C (filtered s m z) - TorusTaylor.hessian s C u‖
  have a := costPos r m
  have b := costPos s m
  have pos : 0 ≤ D := by unfold D; positivity
  calc
    ‖embed r m (y-d)‖ ≤ cost r m * ‖embed s m (y-d)‖ :=
      (embedBound _ _ _).trans (mul_le_mul_of_nonneg_left (normEmbed _ _ _) a)
    _ ≤ cost r m * (cost s m ^ 2 * D * (cost s m * ‖embed r m x‖)) :=
      mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_left
        ((embedBound _ _ _).trans (mul_le_mul_of_nonneg_left (normEmbed _ _ _) b))
        (by positivity))) a
    _ = (cost r m * cost s m ^ 2 * cost s m * D) * ‖embed r m x‖ := by ring
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul_of_nonneg_right
      (budget s r hm) pos).trans small)

def slotsAt (r m : ℕ) (x : Modes m) (i : Fin 3) := derivative i m (lift (embed r m x))

theorem transportGraph (h : TorusConstitutive.Regular T.closed F L) (ht : t ∈ T.closed)
    (x : Modes m) {v : Phase} (e : lift v = fluxGraph (data (F t) (L t) n)
      (filtered (2*n) m x) (slotsAt (2*n) m x)) (p : ℕ) :
    lift (embed (2*p) m (project (2*n) m (TorusModes.filter m v))) =
      TorusGraph.smooth m (fluxGraph (data (F t) (L t) p)
        (filtered (2*p) m x) (slotsAt (2*p) m x)) := by
  apply lowerInjective (2*p)
  rw [lowerMode,← lowerMode (2*n),partialSum,support,TorusGraph.commute,lowerSmooth,
    lowerSmooth,e]
  exact congrArg _ (changeGraph h ht (gradients m _) (gradients m _)
    ((lowerTest _ _ x).trans (lowerTest _ _ x).symm))
def rest (F : Blocks) (L : Lower) (p : ℕ) :=
  remainder (data F L p) (correction F L p)

theorem principalError (hm : 0 < m) (ht : t ∈ T.closed) (h : TorusConstitutive.Regular T.closed F L)
    {z : Modes m} {u : Phase} {b : ℝ}
    (hz : z ∈ domain (system (2*n) C) (2*n) m)
    (hy : u.fst ∈ chartRegion (2*n) C)
    (form : TorusFlux.Variation (2*n) C (data (F t) (L t) n) u)
    (cone : Cone (F t))
    (small : cost (allowance (2*n) (2*p)) m ^ 2 *
      ‖TorusTaylor.hessian (2*n) C (filtered (2*n) m z) - TorusTaylor.hessian (2*n) C u‖ ≤ 1)
    (op : ‖rest (F t) (L t) p‖ + 1 ≤ b) (x : Modes m) :
    ‖lift (embed (2*p) m (fderiv ℝ (vector (restricted (resolution (2*n) C) m)) z x)) -
      leading (TorusWave.principal (TorusPrincipal.wave (F t))) m (embed (2*p) m x)‖ ≤
        b * ‖embed (2*p) m x‖ := by
  obtain ⟨v,law,e⟩ := TorusFlux.form _ C _ hy form _ _ (gradients m (embed (2*n) m x))
  have er := atOrder _ C _ hm hz x law small
  have eq := transportGraph h ht x (n := n) (v := v) e p
  unfold fluxGraph slotsAt at eq
  rw [filtered,ContinuousLinearMap.comp_apply,transfer _ _ _ cone (matchRows _ _ _) (gradients m (embed (2*p) m x)),map_add,map_sum] at eq
  refine (norm_sub_le_norm_sub_add_norm_sub _ (lift (embed (2*p) m
    (project (2*n) m (TorusModes.filter m v)))) _).trans ?_
  rw [← map_sub,iso,eq,leading,add_sub_cancel_left]
  have k : ‖lift (filtered (2*p) m x)‖ ≤ ‖embed (2*p) m x‖ := by
    change ‖lift (TorusModes.filter m (embed (2*p) m x))‖ ≤ _
    rw [TorusGraph.commute]
    exact liftBound _ _
  let R := rest (F t) (L t) p
  have lower := (contractive m (R (lift (filtered (2*p) m x)))).trans
    ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left k (norm_nonneg _)))
  refine (add_le_add er lower).trans ?_
  rw [add_comm,← add_one_mul]
  exact mul_le_mul_of_nonneg_right op (norm_nonneg _)
end Gravity.ClockTangent
