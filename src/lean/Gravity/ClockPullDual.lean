module
public import Gravity.ClockRapid
public import Gravity.ClockRestrictedHessian
public import Gravity.ClockTangentProjection

/-! Pull a differential through the cutoff and turn it into the finite
Hamiltonian vector. The cost of a perturbation is polynomial in the cutoff. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockApprox
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail Filter Set LegendreFlow
open scoped Topology ContDiff
variable {T : Slab} {t : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {X : ℕ → ℝ → E} {Y : ℕ → ℝ → F} {x : ℝ → E} {y : ℝ → F}
open ClockHamilton Realization SpinRealization TorusLimit
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {s m r : ℕ} {C : Coefficients} {Z : ∀ m, ℝ → Modes m}
  {U V W : ℝ → Phase} {profile : TorusScheme.Profile} [TorusScheme.Coding profile]

abbrev Cotangent := Phase →L[ℝ] ℝ

def pull (s m : ℕ) : Cotangent →L[ℝ] Modes m :=
  (sharp m).comp ((ContinuousLinearMap.compL ℝ (Modes m) Phase ℝ).flip (filtered s m))

theorem pairing (s m : ℕ) (d : Cotangent) (w : Modes m) :
    ⟪pull s m d,w⟫.im = d (filtered s m w) := by
  have e := evaluates (d.comp (filtered s m)) 0 w
  rw [vector,(d.comp (filtered s m)).hasFDerivAt.fderiv] at e
  exact e

theorem identifies {d : Cotangent} {z : Modes m}
    (law : ∀ w, ⟪z,w⟫.im = d (filtered s m w)) : z = pull s m d := by
  have e := ClockHamilton.identifies (d.comp (filtered s m)) 0 z (by
    intro w; rw [(d.comp (filtered s m)).hasFDerivAt.fderiv]; exact law w)
  rw [vector,(d.comp (filtered s m)).hasFDerivAt.fderiv] at e
  exact e

theorem costBound (s r m : ℕ) (d : Cotangent) :
    ‖embed r m (pull s m d)‖ ≤ cost r m * cost s m * ‖d‖ := by
  let z := pull s m d
  have cz := pairing s m d (Complex.I • z)
  change ⟪z,Complex.I • z⟫.im = _ at cz
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K] at cz
  have eq : ‖z‖^2 = d (filtered s m (Complex.I • z)) := by simpa [← Complex.ofReal_pow] using cz
  have h₁ := (le_abs_self _).trans (d.le_opNorm (filtered s m (Complex.I • z)))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (filteredBound _ _ _) (norm_nonneg _))
  rw [← eq,norm_smul,Complex.norm_I,one_mul,← mul_assoc,sq] at h₂
  have h₃ : ‖z‖ ≤ ‖d‖ * cost s m := by
    rcases (norm_nonneg z).eq_or_lt with h | h
    · rw [← h]; exact mul_nonneg (norm_nonneg _) (costPos _ _)
    exact le_of_mul_le_mul_right h₂ h
  exact (embedBound _ _ z).trans ((mul_le_mul_of_nonneg_left h₃ (costPos _ _)).trans_eq
    (by ring))

theorem represent {d : Cotangent} {v : Phase}
    (law : ∀ w, symplectic s v w = d w) (m : ℕ) :
    embed s m (pull s m d) = TorusModes.filter m v := by
  rw [← ClockTangent.coarseImage s m v]
  congr 1
  symm
  apply identifies
  intro w
  rw [← form s,ClockTangent.coarseImage,TorusEquation.adjoint,law]
  rfl

theorem dropOrder (s m : ℕ) (z : Modes m) :
    smoother s (embed s m z) = embed 0 m z := by
  simpa only [zero_add] using TorusOrders.lowerEmbed 0 s m z

theorem commute (s m : ℕ) (z : Phase) :
    smoother s (TorusModes.filter m z) = TorusModes.filter m (smoother s z) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective (Prod.ext
    (TorusEquation.commute (symbol m) (symbolBound m) s z.fst) (TorusEquation.commute (symbol m) (symbolBound m) s z.snd))

theorem representLow {d : Cotangent} {v : Phase}
    (law : ∀ w, symplectic 0 (smoother r v) (smoother s w) = d w) (m : ℕ) :
    embed r m (pull s m d) = TorusModes.filter m v := by
  rw [← ClockTangent.coarseImage r m v]
  congr 1
  symm
  apply identifies
  intro w
  rw [← form 0,← dropOrder r,ClockTangent.coarseImage,commute,TorusEquation.adjoint,
    ← law,← dropOrder s,← commute]
  rfl

theorem Fast.pullback {P : ℕ → ℝ → Cotangent} {p : ℝ → Cotangent}
    (h : Fast T P p) (s r : ℕ) :
    Fast T (fun m t => embed r m (pull s m (P m t)) - embed r m (pull s m (p t)))
      (fun _ => 0) := by
  have hu := TorusGradient.unitPos
  apply h.loss (r+1+(s+1)) (TorusConsistency.constant^(r+1+(s+1)))
    (by unfold TorusConsistency.constant; positivity)
  exact Eventually.of_forall fun m t _ => by
    rw [sub_zero,← map_sub,← map_sub,← mul_pow,pow_add]
    exact costBound _ _ _ _
end Gravity.ClockApprox
