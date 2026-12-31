module
public import Gravity.HarmonicCone
public import Gravity.TorusMultiplication
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The eleven by eleven blocks of the principal symbol in the
coordinate basis. The kinetic block is invertible by trace reversal,
including its scalar entry. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusMaterial
open HarmonicJets HarmonicDensity TorusCoordinates TorusFrame
open TorusParseval (Torus)
open TorusMultiplication (MatrixField operator)
open scoped Matrix

def point (B : ℝ) (e : Tetrad) (t x : Vec) : Components →L[ℝ] Components :=
  let L : Components →ₗ[ℝ] Components := {
    toFun := fun u i => HarmonicCone.block B |e.R.det| t x ((frame e).forward u)
      ((frame e).forward (Pi.basisFun ℝ (Fin 11) i))
    map_add' := by
      intro u v
      funext i
      simp only [HarmonicCone.block,cross,map_add,LinearMap.comp_apply,
        LinearMap.add_apply,Pi.add_apply]
      ring
    map_smul' := by
      intro a u
      funext i
      simp only [HarmonicCone.block,cross,map_smul,LinearMap.comp_apply,
        LinearMap.add_apply,LinearMap.smul_apply,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
      ring }
  L.toContinuousLinearMap

theorem test (B : ℝ) (e : Tetrad) (t x : Vec) (u w : Components) :
    ∑ i, point B e t x u i * w i = HarmonicCone.block B |e.R.det| t x
      ((frame e).forward u) ((frame e).forward w) := by
  have a := congrArg ((cross B |e.R.det| t (direction x ((frame e).forward u))).comp
    (frame e).forward) ((Pi.basisFun ℝ (Fin 11)).sum_repr w)
  simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] at a
  refine Eq.trans ?_ a
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem complete (e : Tetrad) {u : Value} (hu : Sym u) :
    (frame e).forward ((frame e).back u) = u := by
  change transform e.E (raw (pack (transform e.R u))) = u
  rw [right (TorusCoordinates.symmetric _ hu),inverse (mul_eq_one_comm.mp e.left)]

theorem separate {p q : Components} (h : ∀ w : Components,
    ∑ i, p i * w i = ∑ i, q i * w i) : p = q := by
  funext a
  simpa [Pi.single_apply] using h (Pi.single a 1)

theorem onto {B : ℝ} (hB : B ≠ 0) (e : Tetrad) {t : Vec}
    (ht : HarmonicSymbol.squared t < 0) :
    Function.Surjective (point B e t t) := by
  intro p
  let r := covector (frame e) p
  let u := HarmonicSymbol.velocity B |e.R.det| t 0 r
  have sym : Sym u := HarmonicSymbol.inverseSymmetric _ _ _ _ _ (fun _ _ => rfl) (representSym _)
  have inv : HarmonicSymbol.momentum B |e.R.det| t u.1 u.2 = r := by
    simpa only [zero_add] using (HarmonicSymbol.inverse hB (volume e) ht 0).2 r
  refine ⟨(frame e).back u,separate fun w => ?_⟩
  rw [test,complete e sym,HarmonicCone.diagonal _ _ _ sym ((frame e).symmetric w),
    ← HarmonicSymbol.pairing,inv]
  exact TorusFrame.dual (frame e) p w

theorem kinetic {B : ℝ} (hB : B ≠ 0) (e : Tetrad) {t : Vec}
    (ht : HarmonicSymbol.squared t < 0) :
    (point B e t t).IsInvertible := by
  have h : Function.Surjective (point B e t t).toLinearMap := onto hB e ht
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr
    (LinearMap.injective_iff_surjective.mpr h)) (LinearMap.range_eq_top.mpr h),rfl⟩


theorem liftInverse {A : MatrixField} (h : ∀ x, (A x).IsInvertible) :
    (operator A).IsInvertible := by
  let D : MatrixField := ⟨fun x => (A x).inverse, continuous_iff_continuousAt.mpr fun x =>
    ((h x).contDiffAt_map_inverse (n := 1)).continuousAt.comp A.continuous.continuousAt⟩
  exact TorusMultiplication.invertible (B := D)
    (fun x _ => (h x).inverse_apply_eq.mpr rfl) (fun x _ => ((h x).inverse_apply_eq.mp rfl).symm)

structure Chart where
  e : Torus → Tetrad
  basis : Continuous fun z => (e z).E
  coframe : Continuous fun z => (e z).R
  timelike : ∀ z, HarmonicSymbol.squared (time (e z)) < 0

variable (c : Chart)

def column (i : Index) : C(Torus,Vec) :=
  ⟨fun z j => (c.e z).E j i, continuous_pi fun j =>
    (continuous_apply i).comp ((continuous_apply j).comp c.basis)⟩

theorem forwardContinuous (u : Components) :
    Continuous fun z => (frame (c.e z)).forward u := by
  have h : Continuous fun z => (c.e z).E * Matrix.of (raw u).1 * (c.e z).Eᵀ :=
    (c.basis.matrix_mul continuous_const).matrix_mul c.basis.matrix_transpose
  exact h.prodMk continuous_const

theorem dirContinuous (a : C(Torus,Vec)) (u : Components) :
    Continuous fun z => direction (a z) ((frame (c.e z)).forward u) := by
  have h := forwardContinuous c u
  have b := a.continuous
  change Continuous fun z => ((fun i j k => a z i * ((frame (c.e z)).forward u).1 j k),
    fun i => a z i * ((frame (c.e z)).forward u).2)
  fun_prop

theorem bilinearContinuous (F : Bilinear) {f g : Torus → Data} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun z => F (f z) (g z) := by
  have a : Continuous fun z => (F (f z)).toContinuousLinearMap :=
    continuous_clm_apply.mpr fun v => (F.flip v).continuous_of_finiteDimensional.comp hf
  exact a.clm_apply hg

def matrix (B : ℝ) (a b : C(Torus,Vec)) : MatrixField :=
  ⟨fun z => point B (c.e z) (a z) (b z),by
    refine continuous_clm_apply.mpr fun u => continuous_pi fun i => ?_
    let w := Pi.basisFun ℝ (Fin 11) i
    let F := B • (curvature - HarmonicDensity.gauge) - (1/2:ℝ) • HarmonicDensity.scalar
    have v := c.coframe.matrix_det.abs
    have p := dirContinuous c b u
    have q := dirContinuous c a w
    exact (v.mul (bilinearContinuous F p q)).add (v.mul (bilinearContinuous F q p))⟩

theorem mass {B : ℝ} (hB : B ≠ 0) :
    (operator (matrix c B (column c 0) (column c 0))).IsInvertible :=
  liftInverse fun z => kinetic hB (c.e z) (c.timelike z)


theorem continuousGram (a b : C(Torus,Vec)) :
    Continuous fun z => HarmonicCone.gram (a z) (b z) := by
  unfold HarmonicCone.gram
  fun_prop

theorem continuousSquare : Continuous fun z => HarmonicSymbol.squared (column c 0 z) := by
  simpa only [HarmonicCone.square] using continuousGram (column c 0) (column c 0)

def lapseField : C(Torus,ℝ) :=
  ⟨fun z => HarmonicCone.lapse (column c 0 z),
    (continuous_const.div (continuousSquare c) fun z => (c.timelike z).ne).sqrt⟩

def shiftField (i : Fin 3) : C(Torus,ℝ) :=
  ⟨fun z => HarmonicCone.shift (column c 0 z) (column c i.succ z),
    (continuousGram (column c 0) (column c i.succ)).neg.div (continuousSquare c)
      fun z => (c.timelike z).ne⟩

def spatialField (i j : Fin 3) : C(Torus,ℝ) :=
  ⟨fun z => HarmonicCone.inverse (column c 0 z) (column c i.succ z) (column c j.succ z),
    (continuousGram _ _).sub (((continuousGram _ _).mul (continuousGram _ _)).div
      (continuousSquare c) fun z => (c.timelike z).ne)⟩

theorem spatialSym (i j : Fin 3) : spatialField c i j = spatialField c j i := by
  apply ContinuousMap.ext
  intro z
  have h (x y : Vec) : HarmonicCone.gram x y = HarmonicCone.gram y x :=
    Finset.sum_congr rfl fun _ _ => by ring
  simp only [spatialField,ContinuousMap.coe_mk,HarmonicCone.inverse]
  rw [h (column c i.succ z),mul_comm]

end Gravity.TorusMaterial
