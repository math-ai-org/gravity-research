module
public import Gravity.ClockPairChart
public import Gravity.ClockTorus

/-! One fixed complex Hilbert space for every Fourier cutoff. The
coordinate lowering maps are those of the physical torus symplectic form. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockPhaseSpace
open TorusModes TorusEmbedding Set Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate

abbrev L := lp (fun _ : Label => ℂ) 2
abbrev Space := WithLp 2 (L × L)

def includeReal : H →L[ℝ] L :=
  let A : H →ₗ[ℝ] L := {
    toFun := fun x => ⟨fun j => ↑(x j),(lp.memℓp x).norm.mono fun j => by
      change ‖(x j : ℂ)‖ ≤ ‖x j‖
      simp⟩
    map_add' := fun x y => lp.ext (funext fun j => Complex.ofReal_add (x j) (y j))
    map_smul' := fun r x => lp.ext (funext fun j => by
      change ((r*x j : ℝ) : ℂ) = r • (x j : ℂ)
      rw [Complex.ofReal_mul,← Complex.coe_smul,smul_eq_mul]) }
  A.mkContinuous 1 (fun x => by
    rw [one_mul]
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖(x i : ℂ)‖ ≤ ‖x i‖
    simp)

theorem realPair (x y : H) : ⟪includeReal x,includeReal y⟫ = (inner ℝ x y : ℂ) := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum,Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  change inner ℂ (x i : ℂ) (y i : ℂ) = ((inner ℝ (x i) (y i) : ℝ) : ℂ)
  simp [RCLike.inner_apply,mul_comm]

def lift (s : ℕ) : Phase →L[ℝ] Space :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ L L).symm.toContinuousLinearMap.comp
    (((includeReal.comp (lower 1)).comp (WithLp.fstL 2 ℝ H H)).prod
      ((includeReal.comp (lower (2*s))).comp (WithLp.sndL 2 ℝ H H)))

def operator : Space →L[ℂ] Space :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ L L).symm.toContinuousLinearMap.comp
    (((Complex.I/2) • WithLp.sndL 2 ℂ L L).prod ((-(Complex.I/2)) • WithLp.fstL 2 ℂ L L))

theorem symmetric : operator.toLinearMap.IsSymmetric := by
  intro u v
  change ⟪operator u,v⟫ = ⟪u,operator v⟫
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪(Complex.I/2) • u.snd,v.fst⟫ + ⟪(-(Complex.I/2)) • u.fst,v.snd⟫ =
    ⟪u.fst,(Complex.I/2) • v.snd⟫ + ⟪u.snd,(-(Complex.I/2)) • v.fst⟫
  simp [inner_smul_left,inner_smul_right,map_ofNat]
  ring

theorem pairing (s : ℕ) (x y : Phase) :
    ⟪lift s x,operator (lift s y)⟫ = Complex.I/2 * (symplectic s x y : ℂ) := by
  rw [WithLp.prod_inner_apply]
  change ⟪includeReal (lower 1 x.fst),(Complex.I/2) • includeReal (lower (2*s) y.snd)⟫ +
    ⟪includeReal (lower (2*s) x.snd),(-(Complex.I/2)) • includeReal (lower 1 y.fst)⟫ =
    Complex.I/2 * ((inner ℝ (lower (2*s) y.snd) (lower 1 x.fst) -
      inner ℝ (lower (2*s) x.snd) (lower 1 y.fst) : ℝ) : ℂ)
  rw [inner_smul_right,inner_smul_right,realPair,realPair,real_inner_comm,
    Complex.ofReal_sub]
  ring

theorem cutoff (s m : ℕ) (x y : Modes m) :
    ⟪lift s (embed s m x),operator (lift s (embed s m y))⟫ =
      Complex.I/2 * (⟪x,y⟫.im : ℂ) := by
  rw [pairing,TorusEmbedding.form]

end Gravity.ClockPhaseSpace
