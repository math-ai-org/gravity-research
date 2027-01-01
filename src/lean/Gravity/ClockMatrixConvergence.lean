module
public import Gravity.ClockPhysicalFlux

/-! Convergence for time-dependent Hessians. A rapid coefficient error
pays for all Fourier weights, uniformly over the inserted mode. -/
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
open TorusDynamical (FiniteFlow)
open TorusRealization (Spectral)
variable [NormedSpace ℝ E] [NormedSpace ℝ F]
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusConcrete (model)
variable {B : ℝ} {D : Data} {R : Field}
open TorusParseval (K volume48)
open TorusParseval (Torus)
open TorusContinuous (realize)
open TorusCoefficients (average)
open ClockLocal (Jet jet)
open ClockSource (reading Background mode)
open ClockCutoff (ratio)
open MeasureTheory
variable (h : 6 ≤ s) {f : Jet → ℝ} {k : K}
open ClockSource (rate)
variable {P Q : Family} {a : K → ℝ → Phase} {d : ℕ}
open ClockSource (adm gauge)
open TorusCoefficients (order)
open HarmonicJets (Index)
open ClockLocal (cutoff)
open SpatialEnergy (Op)
variable {L : ℕ → ℝ → Op Phase} {p : ℕ → ℝ → Form} {q : ℝ → Form}
  {M : ℝ → Op Phase} {b : K → ℝ → Phase}

theorem Good.filter {Y : ℕ → K → ℝ → Phase} (g : Good T Y a) :
    Good T (fun m k t => TorusModes.filter m (Y m k t)) a := by
  obtain ⟨L,hL,d⟩ := g.bound
  refine ⟨?_,g.cont,L,hL,?_⟩
  · intro k t ht
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun m =>
      (dist_triangle _ (TorusModes.filter m (a k t)) _).trans
        (add_le_add (nonexpansive m (Y m k t) (a k t)) le_rfl)) ?_
    simpa only [dist_self,add_zero] using
      ((g.point k t ht).dist (tendsto_const_nhds (x := a k t))).add
        ((filterApprox (a k t)).dist (tendsto_const_nhds (x := a k t)))
  filter_upwards [d] with m e k t ht
  exact ((TorusModes.filter m).le_of_opNorm_le (filterOp m) _).trans
    (by rw [one_mul]; exact e k t ht)

theorem Track.down (j : ℕ) (h : Track T (r+j) P a) :
    Track T r P (fun k t => smoother j (a k t)) :=
  (Good.linear h (smoother j)).congr (Eventually.of_forall fun _ _ _ _ =>
    TorusOrders.lowerEmbed _ _ _ _)

theorem Track.sub (g : Track T r P a) (h : Track T r Q b) :
    Track T r (fun m k t => P m k t - Q m k t) (fun k t => a k t - b k t) :=
  (Good.sub g h).congr (Eventually.of_forall fun _ _ _ _ => (map_sub _ _ _).symm)

theorem Track.add (g : Track T r P a) (h : Track T r Q b) :
    Track T r (fun m k t => P m k t + Q m k t) (fun k t => a k t + b k t) :=
  (Good.add g h).congr (Eventually.of_forall fun _ _ _ _ => (map_add _ _ _).symm)

theorem matrixBound (s r m : ℕ) (d : Form) (x : Modes m) :
    ‖embed r m (matrix s m d x)‖ ≤ cost (r+s+s+2) m * ‖d‖ * ‖embed (r+1) m x‖ := by
  have a := costPos r m
  have b := costPos s m
  have h := (filteredBound s m x).trans (mul_le_mul_of_nonneg_left (normEmbed (r+1) m x) b)
  refine (costBound s r m (d (filtered s m x))).trans
    ((mul_le_mul_of_nonneg_left ((d.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))) (mul_nonneg a b)).trans_eq ?_)
  unfold cost
  rw [show r+s+s+2+1 = r+1+(s+1)+(s+1) by omega,pow_add _ (r+1+(s+1)),
    pow_add _ (r+1)]
  ring

def Apply (s : ℕ) (p : ℕ → ℝ → Form) (P : Family) : Family :=
  fun m k t => matrix s m (p m t) (P m k t)

theorem Track.apply (g : Track T (r+1) P a) (fast : Fast T p q)
    (s : ℕ) (c : ContinuousOn M T.closed)
    (e : ∀ m t, t ∈ T.closed → ∀ x, embed r m (matrix s m (q t) x) =
      TorusModes.filter m (M t (filtered (r+1) m x))) :
    Track T r (Apply s p P) (fun k t => M t (a k t)) := by
  have h : Good T (fun m k t => filtered (r+1) m (P m k t)) a := Good.filter g
  have u := (h.map c).filter
  have v : Track T r (Apply s (fun _ => q) P) (fun k t => M t (a k t)) :=
    u.congr (Eventually.of_forall fun m k t ht => (e m t ht _).symm)
  apply Good.approx v
  intro ε he
  obtain ⟨K,hK,b⟩ := Good.bound g
  filter_upwards [b,fast.priced (r+s+s+2) K hK he] with m z l k t ht
  have a := costPos (r+s+s+2) m
  unfold Apply
  rw [← map_sub,← Pi.sub_apply (f := ⇑(matrix s m (p m t))) (g := ⇑(matrix s m (q t))),← FunLike.coe_sub,← map_sub]
  refine (matrixBound _ _ _ _ _).trans ((mul_le_mul_of_nonneg_left (z k t ht)
    (by positivity)).trans ?_)
  rw [← mul_assoc,mul_right_comm _ _ K]
  exact mul_le_mul_of_nonneg_right (l t ht) (weight _)

end Gravity.ClockApprox
