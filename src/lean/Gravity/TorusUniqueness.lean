module
public import Gravity.TorusEnergyBound

/-! A scalar constraint with zero Cauchy data stays zero on the
whole smooth interval, including both endpoints. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusUniqueness
open TorusPartial TorusUniform TorusIntegral TorusPositive TorusEnergyCurrent
open TorusBianchi TorusCarrier TorusRecovery TorusEnergyBound
open TorusCoordinateField (M)
open TorusSpacetime (Field)
open TorusParseval (Torus volume48)
open HarmonicJets (Index)
open Filter MeasureTheory Set

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {I : Set ℝ} {X : Field} {N β} {t : ℝ} {T : Slab} {f : Event → ℝ}

theorem regular (s : Region I X) (ht : t ∈ I) (a : At f t) (i : Index) :
    At (current X f i) t := by
  have l (j : Index) : At (F X f j) t :=
    TorusUniform.sum fun k => (m s ht j k).mul (a.diff k)
  have u : At (TorusCarrier.norm X f) t :=
    (TorusUniform.sum fun k => (a.diff k).mul (l k)).add (a.mul a)
  exact ((constant 2).mul ((l 0).mul (l i))).sub ((m s ht 0 i).mul u)

theorem point (a : SplitField I X N β) (ht : t ∈ I) (f : Event → ℝ) (z : Torus) :
    0 ≤ current X f 0 (t,z) := by
  rw [value]
  exact nonneg a (p := (t,z)) ht _

theorem estimate (s : Region I X) (ht : t ∈ I) (r : At f t)
    (law : ∀ z, linearWave X f (t,z)) {K : ℝ}
    (b : ∀ z v, |source X (t,z) v| ≤ K * energy (M X (t,z)) v) :
    ‖integral (divergence (current X f)) t‖ ≤ K * integral (current X f 0) t := by
  have g := regular s ht r
  have u : At (divergence (current X f)) t := TorusUniform.sum fun i => (g i).diff i
  apply (norm_integral_le_integral_norm _).trans
  rw [TorusIntegral.integral,← integral_const_mul]
  apply integral_mono (TorusIntegral.integrable u).norm
    ((TorusIntegral.integrable (g 0)).const_mul K)
  intro z
  simp only [Real.norm_eq_abs,TorusEnergyCurrent.balance s (p := (t,z)) ht (r.smooth z) (law z),value]
  exact b z _

theorem zero (s : Region I X) (a : SplitField I X N β) (ht : t ∈ I)
    (r : At f t) (e : integral (current X f 0) t = 0) (z : Torus) :
    state f (t,z) = 0 := by
  have u := regular s ht r 0
  have v : (fun y => current X f 0 (t,y)) =ᵐ[volume] fun _ => 0 :=
    (integral_eq_zero_iff_of_nonneg (point a ht f) (TorusIntegral.integrable u)).mp e
  have w : current X f 0 (t,z) = 0 :=
    congrFun (Measure.eq_of_ae_eq v (TorusIntegral.continuous u) continuous_const) z
  rw [value] at w
  by_contra nz
  exact (TorusEnergyBound.positive a (p := (t,z)) ht nz).ne' w

theorem uniqueness (s : Region I X) (a : SplitField I X N β)
    (j : T.closed ⊆ I) (r : ∀ t ∈ I, At f t)
    (law : ∀ p : Event, p.1 ∈ T.core → linearWave X f p)
    (init : ∀ z, state f (0,z) = 0) (t : ℝ) (ht : t ∈ T.closed) (z : Torus) :
    state f (t,z) = 0 := by
  by_cases pt : T.lo < T.hi
  case neg =>
    have e : t = 0 := by linarith [ht.1,ht.2,T.left,T.right]
    rw [e]
    exact init z
  obtain ⟨K,hK,b⟩ := bound a s j
  let E := integral (current X f 0)
  have d (y : ℝ) (hy : y ∈ T.closed) := conservation (regular s (j hy) (r y (j hy)))
  have start : E 0 = 0 := by
    simp [E,TorusIntegral.integral,value,init,TorusEnergyScale.energyZero]
  let G := integral (divergence (current X f))
  have cg : ContinuousOn G T.closed := by
    intro y hy
    have reg := regular s (j hy) (r _ (j hy))
    have g : At (divergence (current X f)) y := TorusUniform.sum fun i => (reg i).diff i
    exact (TorusIntegral.time g).continuousAt.continuousWithinAt
  have ce : ContinuousOn E T.closed :=
    fun y hy => (d y hy).continuousAt.continuousWithinAt
  have c : ContinuousOn (fun y => K * ‖E y‖) T.closed := continuousOn_const.mul ce.norm
  have bound (y : ℝ) (hy : y ∈ T.closed) : ‖G y‖ ≤ K * ‖E y‖ := by
    apply max_eq_right_iff.mp
    have m : ContinuousOn (fun u => max ‖G u‖ (K * ‖E u‖)) T.closed := by fun_prop
    refine Slab.extend pt m c ?_ y hy
    intro u hu
    have closed : u ∈ T.closed := Ioo_subset_Icc_self hu
    have m := j closed
    apply max_eq_right
    apply (estimate s m (r _ m) (fun z => law (u,z) hu)
      (fun z => b (u,z) closed)).trans
    exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact le_abs_self _) hK
  have q := SpinDynamics.both (F := E) (G := G) hK d bound t ht
  rw [start,norm_zero,zero_mul] at q
  have u := norm_eq_zero.mp (le_antisymm q (norm_nonneg _))
  exact zero s a (j ht) (r _ (j ht)) u z

end Gravity.TorusUniqueness
