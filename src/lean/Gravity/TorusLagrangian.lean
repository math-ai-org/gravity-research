module
public import Gravity.TorusConstitutive
public import Gravity.TorusPhysical

/-! Read the velocity and the force from the same second variation
before the Legendre transformation. The velocity variation is tested
independently of the position variation. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusLagrangian
open TorusModes TorusLegendre TorusGraph TorusSymbol TorusWave TorusJacobian
open TorusPrincipal TorusConstitutive TorusMaterial TorusRows SpatialEnergy
open scoped ContDiff RealInnerProductSpace Topology

theorem paired (s : ℕ) (p u : H) :
    TorusModes.pair s p u = ⟪lower s p,lower s u⟫ := by
  change ⟪lower (2*s) p,u⟫ = _
  rw [two_mul,← TorusBessel.add,lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  simp only [lower,applyMul,Real.inner_apply]
  ring

theorem separates {x y : H} (s : ℕ) (h : ∀ p, ⟪x,lower s p⟫ = ⟪y,lower s p⟫) :
    x = y := by
  have move (u v : H) : ⟪lower s u,v⟫ = ⟪u,lower s v⟫ := by
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    refine tsum_congr fun _ => ?_
    simp only [lower,applyMul,Real.inner_apply]
    ring
  apply TorusBessel.injective s
  exact ext_inner_right ℝ fun p => by rw [move,move,h]

def second (s : ℕ) (C : Coefficients) (y : Phase) (a v u w : H) :=
  fderiv ℝ (fderiv ℝ (action s C)) (y.fst,TorusLegendre.velocity C y) (a,v) (u,w)

theorem momentum (s : ℕ) (C : Coefficients) {y : Phase} (hy : y.fst ∈ chartRegion s C)
    (h : Phase) (w : H) :
    second s C y h.fst (change C y h) 0 w = ⟪lower s h.snd,lower s w⟫ := by
  have a : admissible s C y.fst := interior_subset hy
  have dq := (WithLp.fstL 2 ℝ H H).hasFDerivAt (x := y)
  have dp := (WithLp.sndL 2 ℝ H H).hasFDerivAt (x := y)
  have dv := ((smoothVelocity s C a).differentiableAt (by simp)).hasFDerivAt
  have da : ContDiffAt ℝ 1 (fderiv ℝ (action s C)) (y.fst,TorusLegendre.velocity C y) :=
    (smoothAction s C a _).fderiv_right (by simp)
  have dz := (da.differentiableAt one_ne_zero).hasFDerivAt.comp y (dq.prodMk dv)
  have lhs := (ContinuousLinearMap.apply ℝ ℝ ((0:H),w)).hasFDerivAt.comp y dz
  have rhs := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y
    ((TorusModes.pair s).hasFDerivAt.comp y dp)
  have e := lhs.unique (rhs.congr_of_eventuallyEq (by
    filter_upwards [nearby s C hy] with z hz
    exact (TorusLegendre.regular s C (x := z) hz).momentum w))
  have p := DFunLike.congr_fun e h
  change second s C y h.fst (fderiv ℝ (TorusLegendre.velocity C) y h) 0 w =
    TorusModes.pair s h.snd w at p
  rwa [velocityDerivative s C hy,paired] at p

/-- The position columns of the Hessian. In the source row the
first argument is a velocity, before elimination of that variable. -/
structure Potential where
  time : Op H
  space : Axis → Op H
  source : TorusFlux.Row

variable (B : Blocks) (M : Potential)

def fixedField : Op H := -(B.D.kinetic.inverse.comp M.time)
def fixedFlux (i : Axis) := (B.spaceTime i).comp (fixedField B M) + M.space i

def eliminate := speed B + (fixedField B M).comp (slot (some none))
def coefficients : Lower where
  speed := fixedField B M
  flux := fixedFlux B M
  source := M.source.comp (rest + put.comp (eliminate B M))

def canonical (x : G) (v : H) :=
  B.D.kinetic v + (∑ i, B.timeSpace i (x (d i))) + M.time (x (some none))

def flow (i : Axis) (x : G) (v : H) :=
  B.spaceTime i v + (∑ j, B.spatial i j (x (d j))) + M.space i (x (some none))

def jet (s : ℕ) (a v : H) : G :=
  rest (lowerAll s (lift (WithLp.toLp 2 (a,0)))) + put (lower s v)

def variation (x z : G) :=
  ⟪canonical B M x (x none),z none⟫ +
  (⟪M.source x,z (some none)⟫ + ∑ i, ⟪flow B M i x (x none),z (d i)⟫)

def Represents (s : ℕ) (C : Coefficients) (y : Phase) :=
  ∀ a v u w, second s C y a v u w = variation B M (jet s a v) (jet s u w)

theorem speedLaw (c : Chart) {b : ℝ} (hb : b ≠ 0) (x : G) :
    let A := TorusCharacteristics.system c hb
    A.D.kinetic (speed A x) + (∑ i, A.timeSpace i (x (d i))) = x none := by
  let A := TorusCharacteristics.system c hb
  have e := ((law A.D x _).mp rfl).2
  have cross : A.D.cross (rest x) =
      ∑ i, (A.D.kinetic (A.shift i (x (d i))) + A.timeSpace i (x (d i))) := by
    let f := fun i => (A.D.kinetic.comp (A.shift i) + A.timeSpace i).comp (slot (d i))
    change (∑ i, f i) (rest x) = _
    rw [FunLike.coe_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change A.D.kinetic (A.shift i (rest x (some (some i)))) +
      A.timeSpace i (rest x (some (some i))) = _
    rw [restSlot]
    rfl
  rw [cross,Finset.sum_add_distrib] at e
  change A.D.kinetic (speed A x) + (∑ i, A.timeSpace i (x (d i))) = x none
  rw [speedValue,dragValue,map_add,map_sum,add_assoc]
  exact e.symm


theorem jetTime (s : ℕ) (a v : H) : jet s a v none = lower s v := by
  change slot none (rest _ + put (lower s v)) = _
  rw [map_add,restZero,get,zero_add]

theorem jetSlot (s : ℕ) (a v : H) (i : Option Axis) :
    jet s a v (some i) = lower s (lift (WithLp.toLp 2 (a,(0:H))) (some i)) := by
  change (rest (lowerAll s (lift (WithLp.toLp 2 (a,(0:H)))))) (some i) + (0:H) = _
  rw [restSlot,add_zero]
  rfl

theorem jetField (s : ℕ) (a v : H) : jet s a v (some none) = lower s (lower 1 a) :=
  jetSlot s a v none

theorem jetSpace (s : ℕ) (a v : H) (i : Axis) :
    jet s a v (d i) = lower s (TorusGradient.gradient i a) :=
  jetSlot s a v (some i)

theorem phaseSlot (s : ℕ) (h : Phase) (v : H) (i : Option Axis) :
    jet s h.fst v (some i) = lowerAll s (lift h) (some i) := by
  rw [jetSlot]
  cases i <;> rfl

theorem jetPhase (s : ℕ) (h : Phase) (v : H) :
    jet s h.fst v = rest (lowerAll s (lift h)) + put (lower s v) := by
  apply PiLp.ext
  rintro (_|i)
  · change jet s h.fst v none = slot none (rest _ + put _)
    rw [jetTime,map_add,restZero,get,zero_add]
  · change jet s h.fst v (some i) = rest (lowerAll s (lift h)) (some i) + (0:H)
    rw [phaseSlot,restSlot,add_zero]

theorem timeRow {s : ℕ} {C : Coefficients} {y : Phase} (hy : y.fst ∈ chartRegion s C)
    (r : Represents B M s C y) (h : Phase) :
    canonical B M (lowerAll s (lift h)) (lower s (change C y h)) = lower s h.snd := by
  apply separates s
  intro w
  have e := momentum s C hy h w
  rw [r,variation,jetTime,jetTime,jetField] at e
  simp only [jetSpace,map_zero,inner_zero_right,Finset.sum_const_zero,add_zero] at e
  unfold canonical at *
  simp only [d,phaseSlot] at e
  exact e


theorem eliminateLaw (x : G) (v : H)
    (law : B.D.kinetic (speed B x) + (∑ i, B.timeSpace i (x (d i))) = x none)
    (e : canonical B M x v = x none) : eliminate B M x = v := by
  have inj : Function.Injective B.D.kinetic := by
    obtain ⟨f,hf⟩ := B.D.hessian
    rw [← hf]
    exact f.injective
  have undo : B.D.kinetic (B.D.kinetic.inverse (M.time (x (some none)))) =
      M.time (x (some none)) := (B.D.hessian.inverse_apply_eq.mp rfl).symm
  apply inj
  change B.D.kinetic (speed B x + -B.D.kinetic.inverse (M.time (x (some none)))) = _
  rw [map_add,map_neg,undo,← sub_eq_add_neg,sub_eq_iff_eq_add]
  unfold canonical at e
  have eq := law.trans e.symm
  rw [add_right_comm _ _ (M.time (x (some none)))] at eq
  exact add_right_cancel eq

theorem flowLaw (x : G) (v : H) (hv : eliminate B M x = v) (i : Axis) :
    current B (coefficients B M) i x = flow B M i x v := by
  subst v
  change flux B i x + (B.spaceTime i (fixedField B M (x (some none))) +
    M.space i (x (some none))) =
    B.spaceTime i (speed B x + fixedField B M (x (some none))) +
      (∑ j, B.spatial i j (x (d j))) + M.space i (x (some none))
  rw [fluxValue,map_add]
  abel

theorem spaceRow {s : ℕ} {C : Coefficients} {y : Phase} (r : Represents B M s C y)
    (h : Phase) (hv : eliminate B M (lowerAll s (lift h)) = lower s (change C y h)) (u : H) :
    positionVariation s C y h u =
      ⟪(coefficients B M).source (lowerAll s (lift h)),lower s (lower 1 u)⟫ +
      ∑ i, ⟪current B (coefficients B M) i (lowerAll s (lift h)),lower s (TorusGradient.gradient i u)⟫ := by
  let x := lowerAll s (lift h)
  let v := change C y h
  have a : (coefficients B M).source x = M.source (jet s h.fst v) := by
    change M.source (rest x + put (eliminate B M x)) = _
    rw [show eliminate B M x = lower s v from hv,jetPhase]
  change second s C y h.fst v u 0 = _
  rw [r,variation,jetTime,jetTime,jetField,map_zero,inner_zero_right,zero_add,← a]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jetSpace,flowLaw B M _ _ hv]
  simp only [flow,d,phaseSlot,v]

theorem rows {s : ℕ} {C : Coefficients} {y : Phase} (hy : y.fst ∈ chartRegion s C)
    (c : Chart) {b : ℝ} (hb : b ≠ 0)
    (r : Represents (TorusCharacteristics.system c hb) M s C y) (h : Phase) :
    let A := TorusCharacteristics.system c hb
    eliminate A M (lowerAll s (lift h)) = lower s (change C y h) := by
  exact eliminateLaw _ M _ _ (speedLaw c hb _) (timeRow _ M hy r h)

end Gravity.TorusLagrangian
