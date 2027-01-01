module
public import Gravity.ClockStaticEstimate

/-! The limiting equal-time bracket is the symplectic product of
the two independently differentiated energies. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockStatic
open Filter Set Topology MeasureTheory
open TorusModes TorusParseval TorusFrame TorusContinuous
open ClockLocal (Jet jet)
open TorusCoefficients (average)
open TorusTail (smoother)
open TorusGraph (Slot)
open TorusRegularPath (Smooth)
open ClockSource
open scoped RealInnerProductSpace ContDiff
variable {s : ℕ} (h : 6 ≤ s) {F : Jet → ℝ} {x : Phase}
open TorusEmbedding (embed project)
open TorusScheme (filtered)
open ClockApprox (Fast fieldOf response pull ScalarField)
open TorusConsistency (cost)

def finite (F : Jet → ℝ) (x : Phase) (m : ℕ) (v : H) := embed 0 m (kick h F x m v)

theorem strong (sm : SmoothData x) (r : Regular h x F) (v : H) :
    Tendsto (fun m => finite h F x m v) atTop (𝓝 (impulse h F x v)) := by
  have d : Tendsto (fun m => finite h F x m v - TorusModes.filter m (impulse h F x v))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have p : 0 < ‖v‖ + 1 := by positivity
    filter_upwards [estimate h sm r (div_pos he p)] with m hm
    rw [dist_zero_right]
    exact (hm v).trans_lt (by
      rw [div_mul_eq_mul_div,div_lt_iff₀ p]
      linarith)
  simpa only [sub_add_cancel,zero_add] using d.add (filterApprox (impulse h F x v))

theorem bounded (sm : SmoothData x) (r : Regular h x F) :
    ∀ᶠ m in atTop, ∀ v, ‖finite h F x m v‖ ≤ (1 + ‖impulse h F x‖) * ‖v‖ := by
  filter_upwards [estimate h sm r one_pos] with m hm v
  rw [add_mul]
  refine (norm_le_norm_sub_add _ (TorusModes.filter m (impulse h F x v))).trans
    (add_le_add (hm v) ?_)
  apply ((TorusModes.filter m).le_of_opNorm_le (filterOp m) _).trans
  rw [one_mul]
  exact (impulse h F x).le_opNorm v

def bracket (F : Jet → ℝ) (x : Phase) (v w : H) :=
  symplectic 0 (impulse h F x v) (impulse h F x w)

theorem bilinearLimit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E →L[ℝ] ℝ) {f g : ℕ → E} {a b : E}
    (u : Tendsto f atTop (𝓝 a)) (v : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun m => L (f m) (g m)) atTop (𝓝 (L a b)) := by
  have c : Continuous (fun x : E × E => L x.1 x.2) :=
    (L.continuous.comp continuous_fst).clm_apply continuous_snd
  exact c.continuousAt.tendsto.comp (u.prodMk_nhds v)

theorem convergence (sm : SmoothData x) (r : Regular h x F) (v w : H) :
    Tendsto (fun m => symplectic 0 (finite h F x m v) (finite h F x m w))
      atTop (𝓝 (bracket h F x v w)) :=
  bilinearLimit (symplectic 0) (strong h sm r v) (strong h sm r w)

end Gravity.ClockStatic
