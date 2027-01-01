module
public import Gravity.ClockDifferentTimes

/-! Select a finite positive quadrature at each cutoff, then one initial state
for the full interval. The number of test modes need not be bounded. -/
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


variable {S I P K : ℕ → Type} [∀ M, Fintype (S M)] [∀ M, DecidableEq (S M)]
  [∀ M, Fintype (I M)] [∀ M, DecidableEq (I M)] [∀ M, Fintype (K M)]
  [∀ M, TopologicalSpace (P M)] [∀ M, FirstCountableTopology (P M)]
  (W : ∀ M, Device (S M) (I M) (P M))

theorem states (hab : a ≤ b) (p : ∀ M, K M → P M) (basis : ∀ M, tested (W M) (p M) a b)
    (B : F →L[ℂ] F) (sym : B.toLinearMap.IsSymmetric)
    (e : ∀ M, K M × Bool ↪ Mode × α)
    (x : ℕ → Mode × α → ℝ → F) (y : Mode × α → ℝ → F) {C : ℝ}
    (cx : ∀ M i, ContinuousOn (x M i) (Icc a b))
    (cy : ∀ i, ContinuousOn (y i) (Icc a b))
    (strong : ∀ i t, t ∈ Icc a b → Tendsto (fun M => x M i t) atTop (𝓝 (y i t)))
    (growth : ∀ M i t, t ∈ Icc a b → ‖x M i t‖ ≤ C * ratio i.1)
    (rep : ∀ᶠ M in atTop, ∀ i j s t, s ∈ Icc a b → t ∈ Icc a b →
      form (symplectic (S M)) (paths (W M) a b (p M) i s) (paths (W M) a b (p M) j t) =
        ⟪x M (e M i) s,B (x M (e M j) t)⟫)
    (iso : ∀ i j s t, s ∈ Icc a b → t ∈ Icc a b → ⟪y i s,B (y j t)⟫ = 0) :
    ∃ u : ∀ M, ClockPackets.Family (S M), (∀ M, prepared (W M) (u M)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ᶠ J in atTop, ∀ t ∈ Icc a b, ∀ p ∈ (W M).K,
        4 * signal (W M) (u M) J t p ^ 2 < ε := by
  let g := fun M => paths (W M) a b (p M)
  have c (M : ℕ) : ContinuousOn
      (fun t => ∑ i, ‖x M (e M i) t - y (e M i) t‖^2) (Icc a b) :=
    continuousOn_finsetSum _ fun i _ => ((cx M _).sub (cy _)).norm.pow 2
  choose d eq h using fun M =>
    simultaneous hab (g M) (pathsContinuous (W M) (p M)) (c M)
  let L := fun M => sampled (d M) (g M)
  let X := fun M => vector (d M) (x M ∘ e M)
  let Y := fun M => vector (d M) (y ∘ e M)
  have z (M : ℕ) : ∀ i j, ⟪Y M i,B.toLinearMap (Y M j)⟫ = 0 :=
    isotropic (d M) (y := y ∘ e M) B.toLinearMap (fun i j => iso _ _)
  let R := fun M => Matrix.of fun i j => ⟪X M i,B.toLinearMap (X M j)⟫
  have hs := sampledLimit hab d e x y cx cy strong growth eq
  have pos : 0 ≤ (measure a b).real univ * ((‖B‖*(2*C))^2 * ∑' i : Mode × α, ratio i.1^2) :=
    mul_nonneg measureReal_nonneg (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))
  have lim := traceLimit B.toLinearMap sym X Y z R (fun _ _ _ => rfl) hs pos
    (fun M => bounded (d M) (e M) B (x M) y (growth M)
      (fun i t ht => le_of_tendsto (strong i t ht).norm
        (Eventually.of_forall fun n => growth n i t ht)))
  refine uniform W L (fun M => sampledReal _ _) hab
    (fun M => indexed _ _ hab (basis M) (h M)) (lim.congr' ?_)
  filter_upwards [rep] with M hM
  have r : Complex.I • ((L M)ᴴ * symplectic (S M) * L M) = R M :=
    Matrix.ext (pairing (d M) (g := g M) (x := x M ∘ e M) _ B.toLinearMap hM)
  rw [← r,ClockTrace.phase]

end Gravity.ClockQuadratureTime
