module
public import Gravity.ClockSampleStates

/-! Reduction to the classical cutoff problem. The comparison of brackets
in the two phase spaces uses only values, including at the endpoints. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockQuadratureTime
open Set Filter Topology MeasureTheory
open Matrix
open ClockBoson hiding energy
open scoped ComplexConjugate ComplexInnerProductSpace Matrix
variable {α κ : Type} [Fintype α] [Fintype κ] {a b : ℝ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
open ClockHilbert ClockCutoff


variable [NormedSpace ℝ F]
structure Curve (a b : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  val : ℝ → F
  slope : ℝ → F
  deriv : ∀ t ∈ Icc a b, HasDerivAt val (slope t) t
  cont : ContinuousOn slope (Icc a b)

def bundle (x : Mode × α → Curve a b F) (i : Mode × α × Bool) :=
  jet a b (x (i.1,i.2.1)).val (x (i.1,i.2.1)).slope i.2.2

omit [Fintype α] [InnerProductSpace ℂ F] in
theorem bundleContinuous (x : Mode × α → Curve a b F) (i : Mode × α × Bool) :
    ContinuousOn (bundle x i) (Icc a b) := by
  unfold bundle jet
  split_ifs
  · exact fun t ht => ((x _).deriv t ht).continuousAt.continuousWithinAt
  · exact continuousOn_const
  exact (x _).cont

def double (e : κ ↪ Mode × α) : κ × Bool ↪ Mode × α × Bool :=
  (e.prodMap (Function.Embedding.refl Bool)).trans (Equiv.prodAssoc _ _ _).toEmbedding

variable {S I P K : ℕ → Type} [∀ M, Fintype (S M)] [∀ M, DecidableEq (S M)]
  [∀ M, Fintype (I M)] [∀ M, DecidableEq (I M)] [∀ M, Fintype (K M)]
  [∀ M, TopologicalSpace (P M)] [∀ M, FirstCountableTopology (P M)]
  (W : ∀ M, Device (S M) (I M) (P M))

/-- The hypotheses on the continuum concern individual smooth modes.
No convergence of trace norms, quantum signals or covariance costs is assumed. -/
theorem joint (hab : a ≤ b) (p : ∀ M, K M → P M) (basis : ∀ M, tested (W M) (p M) a b)
    (B : F →L[ℂ] F) (sym : B.toLinearMap.IsSymmetric)
    (e : ∀ M, K M ↪ Mode × α)
    (x : ℕ → Mode × α → Curve a b F) (y : Mode × α → Curve a b F) {C : ℝ}
    (strong : ∀ i t, t ∈ Icc a b → Tendsto (fun M => (x M i).val t) atTop (𝓝 ((y i).val t)))
    (rates : a < b → ∀ i t, t ∈ Icc a b →
      Tendsto (fun M => (x M i).slope t) atTop (𝓝 ((y i).slope t)))
    (growth : ∀ M i t, t ∈ Icc a b → ‖(x M i).val t‖ ≤ C * ratio i.1)
    (growthD : a < b → ∀ M i t, t ∈ Icc a b → ‖(x M i).slope t‖ ≤ C * ratio i.1)
    (rep : ∀ᶠ M in atTop, ∀ i j s t, s ∈ Icc a b → t ∈ Icc a b →
      form (symplectic (S M)) (mode (W M) (p M i) s) (mode (W M) (p M j) t) =
        ⟪(x M (e M i)).val s,B ((x M (e M j)).val t)⟫)
    (iso : ∀ i j s t, s ∈ Icc a b → t ∈ Icc a b → ⟪(y i).val s,B ((y j).val t)⟫ = 0) :
    ∃ u : ∀ M, ClockPackets.Family (S M), (∀ M, prepared (W M) (u M)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ᶠ J in atTop, ∀ t ∈ Icc a b, ∀ p ∈ (W M).K,
        4 * signal (W M) (u M) J t p ^ 2 < ε := by
  refine states W hab p basis B sym (fun M => double (e M)) (fun M => bundle (x M))
    (bundle y) (C := C) (fun M => bundleContinuous _) (bundleContinuous _) ?_ ?_ ?_ ?_
  · intro i t ht
    simp only [bundle,jet]
    split_ifs with h h
    · exact strong _ _ ht
    · exact tendsto_const_nhds
    exact rates (lt_of_le_of_ne hab h) _ _ ht
  · intro M i t ht
    simp only [bundle,jet]
    split_ifs with h h
    · exact growth _ _ _ ht
    · rw [norm_zero]
      exact (norm_nonneg _).trans (growth M (i.1,i.2.1) t ht)
    exact growthD (lt_of_le_of_ne hab h) M (i.1,i.2.1) t ht
  · filter_upwards [rep] with M hM i j s t hs ht
    exact extend hab _ B (mode (W M) (p M i.1)) (rate (W M) (p M i.1))
      (mode (W M) (p M j.1)) (rate (W M) (p M j.1))
      _ _ _ _ (modeDerivative _ _) (modeDerivative _ _)
      (x M (e M i.1)).deriv (x M (e M j.1)).deriv (hM i.1 j.1) i.2 j.2 hs ht
  intro i j s t hs ht
  exact nullJet hab B _ _ _ _ (y (i.1,i.2.1)).deriv (y (j.1,j.2.1)).deriv
    (iso _ _) i.2.2 j.2.2 hs ht

end Gravity.ClockQuadratureTime
