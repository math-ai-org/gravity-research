module
public import Gravity.TorusKernel
public import Gravity.TorusTail
public import Gravity.TorusLimit

/-! Local coefficient tests for the Fourier evolution. The tests are made
at arbitrary finite points near a reference state. In particular they
do not quantify over solutions of the finite equations. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusStability
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusEmbedding TorusScheme TorusLegendre TorusGraph TorusTail
open Realization SpinRealization SpatialEnergy Filter
open scoped Topology RealInnerProductSpace

structure Matrices where
  S : Phase → Op G
  A : Phase → Fin 3 → Op G

variable (s : ℕ) (C : Coefficients) (M : Matrices)

def rhs := TorusEquation.drift s (velocity C) (action s C)

def operatorAt (m : ℕ) (x : Phase) := M.S (TorusModes.filter m x)

def change (m : ℕ) (x : Phase) := fderiv ℝ (operatorAt M m) x (rhs s C m x)

def leading (m : ℕ) (x e : Phase) :=
  ∑ i, smooth m (M.A (TorusModes.filter m x) i (derivative i m (lift e)))

/-- Matrix conditions at W = Fₘx. The last estimate concerns only the
difference of the vector field at two states. -/
structure Estimates (m : ℕ) (x y : Phase) (b c : ℝ) : Prop where
  diff : DifferentiableAt ℝ (operatorAt M m) x
  bounded : ‖operatorAt M m x‖ ≤ b
  time : ‖change s C M m x‖ ≤ b
  coeff : ∀ i, ‖M.A (TorusModes.filter m x) i‖ ≤ b
  translate : TorusKernel.Lipschitz (operatorAt M m x) c
  product : ∀ i, TorusKernel.Lipschitz (operatorAt M m x * M.A (TorusModes.filter m x) i) c
  budget : ∀ i, TorusKernel.moment (TorusKernel.derivativeSymbol i) * c ≤ b
  nonlinear : ‖lift (rhs s C m x - rhs s C m y) - leading M m x (x-y)‖ ≤ b * ‖x-y‖

structure Point (m : ℕ) (x y : Phase) (b c : ℝ) : Prop extends Estimates s C M m x y b c where
  sym : Sym (operatorAt M m x)
  positive : ∀ v, ‖v‖^2 ≤ energy (operatorAt M m x) v
  principal : ∀ i, Sym (operatorAt M m x * M.A (TorusModes.filter m x) i)

def cost (c : ℝ) := TorusKernel.moment TorusKernel.base * c

/-- Bounds on the principal part and the time derivative of its
symmetrizer. These also apply when the coefficients are evaluated on
an unfiltered reference curve. -/
structure Control (S R : Op G) (A : Fin 3 → Op G) (b c : ℝ) : Prop where
  bounded : ‖S‖ ≤ b
  time : ‖R‖ ≤ b
  coeff : ∀ i, ‖A i‖ ≤ b
  translate : TorusKernel.Lipschitz S c
  product : ∀ i, TorusKernel.Lipschitz (S * A i) c
  budget : ∀ i, TorusKernel.moment (TorusKernel.derivativeSymbol i) * c ≤ b
  sym : Sym S
  positive : ∀ v, ‖v‖^2 ≤ energy S v
  principal : ∀ i, Sym (S * A i)

/-- Energy estimate for a filtered principal part and an arbitrary
lower order term. This also applies to a single tangent vector. -/
theorem principalAt {m : ℕ} {x w : Phase} {b c δ : ℝ} {S R : Op G} {A : Fin 3 → Op G}
    (hm : 0 < m) (p : Control S R A b c)
    (small : ‖lift w - (∑ i, smooth m (A i (derivative i m (lift x))))‖ ≤ b * ‖x‖ + δ) :
    Nonempty (Principal (Fin 3) (smooth m) S R (lift x) (lift w)
      b (cost c) (2*TorusGradient.unit) m δ) := by
  refine ⟨{
    A := A
    D := fun i => derivative i (2*m)
    r := lift w - (∑ i, smooth m (A i (derivative i m (lift x))))
    comm := fun _ => TorusKernel.filterCommutator hm p.translate _
    grad := fun i => by rw [exactOnBand]; exact bound i m _
    filter := selfAdjoint m
    contract := contractive m _
    sym := p.sym
    coercive := p.positive _
    bounded := p.bounded
    time := p.time
    coeff := p.coeff
    principalSym := p.principal
    ibp := fun i => ibp i (2*m) _ _
    space := fun i => (TorusKernel.derivativeCommutator (show 0 < 2*m by omega) i
      (p.product i) _).trans (mul_le_mul_of_nonneg_right (p.budget i) (norm_nonneg _))
    lower := by rw [iso]; exact small
    equation := ?_ }⟩
  simp only [exactOnBand,add_sub_cancel]

theorem decomposeAt {m : ℕ} {x y v : Phase} {b c δ : ℝ} {S R : Op G} {A : Fin 3 → Op G}
    (hm : 0 < m) (p : Control S R A b c)
    (nonlinear : ‖lift (rhs s C m x - rhs s C m y) -
      (∑ i, smooth m (A i (derivative i m (lift (x-y)))))‖ ≤ b * ‖x-y‖)
    (defect : ‖rhs s C m y - v‖ ≤ δ) :
    Nonempty (Principal (Fin 3) (smooth m) S R (lift (x-y))
      (lift (rhs s C m x - v)) b (cost c) (2*TorusGradient.unit) m δ) := by
  let a := lift (rhs s C m x - rhs s C m y) - (∑ i, smooth m (A i (derivative i m (lift (x-y)))))
  let d := lift (rhs s C m y - v)
  apply principalAt hm p
  have e : lift (rhs s C m x - v) - (∑ i, smooth m (A i (derivative i m (lift (x-y))))) = a+d := by
    simp only [a,d,map_sub]
    abel
  rw [e]
  exact (norm_add_le a d).trans (add_le_add nonlinear ((iso _).trans_le defect))

theorem decompose {m : ℕ} {x y v : Phase} {b c δ : ℝ} (hm : 0 < m) (p : Point s C M m x y b c)
    (defect : ‖rhs s C m y - v‖ ≤ δ) :
    Nonempty (Principal (Fin 3) (smooth m) (operatorAt M m x) (change s C M m x)
      (lift (x-y)) (lift (rhs s C m x - v)) b (cost c) (2*TorusGradient.unit) m δ) := by
  exact decomposeAt s C (x := x) (A := M.A (TorusModes.filter m x)) hm
    ⟨p.bounded,p.time,p.coeff,p.translate,p.product,p.budget,p.sym,p.positive,p.principal⟩
    p.nonlinear defect

def size (b K : ℝ) (y : Phase) := K + Real.sqrt b * ‖y‖
def error (r : ℕ) (b K : ℝ) (y : Phase) (m : ℕ) := TorusTail.tail r m * size b K y

theorem vanishes {r : ℕ} (hr : 0 < r) (b K : ℝ) (y : Phase) :
    Tendsto (error r b K y) atTop (𝓝 0) := by
  unfold error
  simpa only [zero_mul] using (small hr).mul_const (size b K y)

theorem initial {m r : ℕ} {b K : ℝ} {y : Phase} {A : Op G}
    (hm : 0 < m) (hb : 0 ≤ b) (hk : 0 ≤ K) (ha : ‖A‖ ≤ b) :
    energy (pull A) (hard m (smoother r y) - smoother r y) ≤ (error r b K y m)^2 := by
  refine (upper A ha _).trans ?_
  have hu := TorusGradient.unitPos
  have h : 0 ≤ TorusTail.tail r m := by unfold TorusTail.tail; positivity
  rw [← Real.sq_sqrt hb,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [error,size,Real.sq_sqrt hb,mul_add]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [mul_left_comm (TorusTail.tail r m)]
  exact mul_le_mul_of_nonneg_left (projection hm r y) (Real.sqrt_nonneg _)

def Tests (U V : ℝ → Phase) (T : Slab) (ρ b c K : ℝ) (r : ℕ) :=
  ∀ᶠ m in atTop, ∀ t, t ∈ T.closed →
    ‖rhs s C m (U t) - V t‖ ≤ TorusTail.tail r m * K ∧
    ∀ z : Modes m, ‖embed s m z - U t‖ ≤ ρ → Point s C M m (embed s m z) (U t) b c


theorem stability {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {U V : ℝ → Phase} {T : Slab} {ρ b c K : ℝ} {r : ℕ} {y : Phase} (hb : 0 ≤ b) (hk : 0 ≤ K)
    (du : ∀ t, t ∈ T.closed → HasDerivAt U (V t) t) (init : U 0 = smoother r y)
    (h : Tests s C M U V T ρ b c K r) :
    Stability μ s (velocity C) (action s C) (Fin 3) U T ρ b (cost c) (2*TorusGradient.unit)
      (error r b K y) := by
  filter_upwards [eventually_gt_atTop 0,h] with m hm checks
  intro a aT q start traj near
  let x := fun t => embed s m (q t)
  let S := fun t => operatorAt M m (x t)
  let R := fun t => change s C M m (x t)
  have point (t : ℝ) (ht : t ∈ a.closed) : Point s C M m (x t) (U t) b c :=
    (checks t (aT ht)).2 (q t) (near t ht)
  have hu := TorusGradient.unitPos
  have hp : 0 ≤ TorusTail.tail r m := by unfold TorusTail.tail; positivity
  refine ⟨fun t => pull (S t),fun t => pull (R t),fun t => rhs s C m (x t) - V t,
    show 0 ≤ error r b K y m by unfold error size; positivity,?_,?_⟩
  · have b₀ : ‖S 0‖ ≤ b := (point 0 a.zero).bounded
    change energy (pull (S 0)) (embed s m (q 0) - U 0) ≤ _
    rw [start,partialSum,init]
    exact initial hm hb hk b₀
  · intro t ht
    have dx : HasDerivAt x (rhs s C m (x t)) t :=
      TorusEquation.evolution s (velocity C) (action s C) traj ht
    have p := point t ht
    have ds : HasDerivAt S (R t) t := p.diff.hasFDerivAt.comp_hasDerivAt t dx
    have e : ‖rhs s C m (U t) - V t‖ ≤ error r b K y m :=
      (checks t (aT ht)).1.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hp)
    obtain ⟨data⟩ := decompose s C M hm p e
    exact ⟨dx.sub (du t (aT ht)),pullDerivative ds,
      ⟨.ambient lift (smooth m) (S t) (R t) iso (commute m)
        (pullPair (S t)) (pullPair (R t)) data⟩⟩

def scaleFactor (b c : ℝ) (T : Slab) :=
  Real.sqrt (2 * Real.exp ((exponent (Fin 3) b (cost c) (2*TorusGradient.unit)+1)*T.radius))

open TorusLimit GaugeVariation
open LocalVariation (path)

theorem realization {Y α : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {B g : ℝ}
    (frames : α → LocalVariation.Input (system s C) B) (base : α) (unit : 2*B*g^2 = 1) :
    ∃ D : ∀ m, Apparatus s C m, (∀ m, SpinDecode.Observables (D m)) ∧
    ∀ (U V : ℝ → Phase) (T : Slab) (ρ b c K : ℝ) (r : ℕ) (y : Phase) (M : Matrices),
    T.lo < T.hi → 0 < ρ → ContinuousOn U T.closed → ContinuousOn V (TimeTest.interiorTime T) →
    0 ≤ b → 0 ≤ c → 0 ≤ K → 0 < r → U 0 = smoother r y →
    (∀ t, t ∈ T.closed → HasDerivAt U (V t) t) →
    (∀ t, t ∈ T.closed → (U t).fst ∈ chartRegion s C) →
    Tests s C M U V T ρ b c K r →
    (∀ a t, t ∈ T.core → U t ∈ (frames a).region) →
    Geometry (path (frames base) U V) (fun a => path (frames a) U V) T →
    Reduction Y (path (frames base) U V) T → Initial (path (frames base) U V) g →
    ∃ Z : ∀ m, ℝ → Modes m, (∀ m, Z m 0 = project s m (U 0)) ∧
      (∀ᶠ m in atTop, Trajectory (chart m) (domain (system s C) s m)
        (restricted (resolution s C) m) (Z m) T ∧ ∀ t, t ∈ T.closed →
          ‖embed s m (Z m t) - U t‖ ≤ error r b K y m * scaleFactor b c T) ∧
      EinsteinLimit.Limit (resolution s C) D Z U V T (frames base) g ∧
      Joint s C D Z U T ∧
      ∀ t, t ∈ T.closed → ScalarExperiment.Recovery (resolution s C) D Z t (U t) := by
  -- The ambient proof uses no integral kernel.
  let μ := MeasureTheory.Measure.dirac (0:ℝ)
  obtain ⟨D,obs,main⟩ := TorusLimit.conditional s C (ι := Fin 3) (Y := Y) μ frames base unit
  refine ⟨D,obs,?_⟩
  intro U V T ρ b c K r y N pt pρ cont cv hb hc hk hr init du ok tests region geom wave data
  have est := stability s C N μ hb hk du init tests
  have hc₀ : 0 ≤ cost c := mul_nonneg (TorusKernel.momentPos _) hc
  have hd : 0 ≤ 2*TorusGradient.unit := mul_nonneg (by norm_num) TorusGradient.unitPos.le
  obtain ⟨Z,start,flow,result,joint,read⟩ := main U V T ρ b (cost c) (2*TorusGradient.unit)
    (error r b K y) pt pρ cont cv hb hc₀ hd (vanishes hr b K y) (fun t h => du t (Set.Ioo_subset_Icc_self h)) ok
    est region geom wave data
  refine ⟨Z,start,?_,result,joint,read⟩
  filter_upwards [eventually_gt_atTop 0,flow,est,result.2.2.2.2.1 ρ pρ] with m hm traj h near
  obtain ⟨A,R,w,hδ,e₀,e⟩ := h T Set.Subset.rfl (Z m) (start m) traj
    (fun t ht => (near t ht).le)
  exact ⟨traj,uniformWitness (by exact_mod_cast hm : (0:ℝ) < m) hb hc₀ hd hδ e₀
    (fun t ht => (e t ht).1) (fun t ht => (e t ht).2.1)
    (fun t ht => Classical.choice (e t ht).2.2)⟩
end Gravity.TorusStability
