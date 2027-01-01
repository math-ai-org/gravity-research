module
public import Gravity.ClockPurity

/-! Fixed-cutoff limit on product states. The symbol is evaluated at
the empirical point before passing to the limiting pure row. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockReadout
open SpinWave SpinFourier SpinRows Set Filter Topology ClockSymbol
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ ι : Type} [Fintype σ] {N : ℕ}

theorem phaseExpect (A : Op (Row σ)) (v : Row σ) (z : ℂ) (h : ‖z‖ = 1) :
    expect A (z • v) = expect A v := by
  unfold expect
  rw [map_smul,inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_mul',h]
  simp

theorem phaseVariance (A : Op (Row σ)) (v : Row σ) (z : ℂ) (h : ‖z‖ = 1) :
    variance A (z • v) = variance A v := by
  rw [variance,centeredRow,phaseExpect A v z h,map_smul,norm_smul,h,one_mul]
  rfl

theorem continuousVar : Continuous (Function.uncurry (variance (σ := σ))) := by
  change Continuous fun p : Op (Row σ) × Row σ =>
    ‖p.1 p.2 - (⟪p.2,p.1 p.2⟫).re • p.2‖^2
  fun_prop

variable [Fintype ι] [DecidableEq ι]

theorem continuousTangent (o : ι → Op (Row σ)) (f : Test ι) :
    Continuous (tangent o f) := by
  have cp : Continuous (point (ι := ι)) := PiLp.continuous_toLp _ _
  apply continuous_finsetSum
  intro i _
  have d : Continuous (fun x => SpinCopy.gradient f x i) := by
    simp only [SpinCopy.gradient,EuclideanSpace.basisFun_apply]
    exact Complex.continuous_re.comp ((diff f i).continuous.comp cp |>.congr
      (fun x => diffApply f i (point x)))
  exact d.smul continuous_const

variable {v : Row σ} {q : ∀ J, Fin J → Row σ}

omit [Fintype ι] [DecidableEq ι] in
theorem empiricalLimit (hv : ‖v‖ = 1) (unit : ∀ J j, ‖q J j‖ = 1)
    (pure : Tendsto (fun J => meanDefect v (q J)) atTop (𝓝 0)) (o : ι → Op (Row σ)) :
    Tendsto (fun J => empirical o (q J)) atTop (𝓝 (SpinCopy.coordinates o v)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := pureAverage (p := fun _ => o i) tendsto_const_nhds expect
    (by unfold Function.uncurry expect; fun_prop) phaseExpect hv unit pure
  simpa only [empirical, SpinCopy.coordinates,div_eq_inv_mul] using h

variable [Nonempty σ]

theorem productLimit (hv : ‖v‖ = 1) (unit : ∀ J j, ‖q J j‖ = 1)
    (pure : Tendsto (fun J => meanDefect v (q J)) atTop (𝓝 0))
    {o : ι → Op (Row σ)} (self : ∀ i, IsSelfAdjoint (o i)) {f : Test ι}
    (hf : ∀ z, conj (f z) = f z) :
    Tendsto (fun J => 4 * pulse o f (q J)^2) atTop
      (𝓝 (4 * variance (tangent o f (SpinCopy.coordinates o v)) v)) := by
  have g := ((continuousTangent o f).tendsto _).comp (empiricalLimit hv unit pure o)
  have lim := (pureAverage g variance continuousVar phaseVariance hv unit pure).sqrt
  let u := fun J => Real.sqrt (avgVariance (tangent o f (empirical o (q J))) (q J))
  have t : Tendsto (fun J : ℕ => size o f / Real.sqrt J) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have h : Tendsto (fun J => pulse o f (q J) - u J) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ t
    filter_upwards [eventually_gt_atTop 0] with J hp
    exact independent (unit J) self hf hp
  have conv : Tendsto (fun J => pulse o f (q J)) atTop
      (𝓝 (Real.sqrt (variance (tangent o f (SpinCopy.coordinates o v)) v))) := by
    change Tendsto u _ _ at lim
    simpa only [zero_add,sub_add_cancel] using h.add lim
  simpa only [Real.sq_sqrt (show 0 ≤ variance (tangent o f (SpinCopy.coordinates o v)) v
    from sq_nonneg _)] using (conv.pow 2).const_mul 4

end Gravity.ClockReadout
