module
public import Gravity.ClockImmersion

/-! Intertwining of the two vector fields on the physical chart, and
of their first variations. Equality is needed on a neighborhood, not
merely on the reference trajectory. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLie
open SpinRows SpinWave SpinFourier ClockSymbol SpinSymbol ClockBoson
open Set Filter Topology
open scoped ComplexConjugate ComplexInnerProductSpace
variable {ι τ : Type} [Fintype ι] [Fintype τ] {c : ι → ι → ι → ℝ}
open SpinChart SpinRealization
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  (C : Chart V τ n) {o : ι → Op (Row τ)} {z : V}

def hamilton (H : V → ℝ) (Y : V → V) (x : V) :=
  DifferentiableAt ℝ H x ∧ ∀ w, C.form (Y x) w = fderiv ℝ H x w

theorem push (ho : ∀ i, IsSelfAdjoint (o i)) (law : LieLaw o 1 c)
    (reg : ContDiff ℝ ∞ C.Ψ) (inside : ‖encode C z‖ < 1)
    {H : V → ℝ} {v : V} (diff : DifferentiableAt ℝ H z)
    (ham : ∀ w, C.form v w = fderiv ℝ H z w)
    {f : Test ι} (rep : Represents C o f H z) :
    velocity (scaled n c) f (embed C o z) = fderiv ℝ (embed C o) z v := by
  let Z := fun t : ℝ => z + t • v
  have h : HasDerivAt Z v 0 := by
    simpa [Z] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have e : Z 0 = z := by simp [Z]
  have l := ((smoothAt C o reg inside).differentiableAt (by norm_num)).hasFDerivAt
  have a := (show HasFDerivAt (embed C o) (fderiv ℝ (embed C o) z) (Z 0) from e.symm ▸ l)
    |>.comp_hasDerivAt 0 h
  apply PiLp.ext
  intro i
  have d := canonical C ho law h (by rwa [e]) (H := H) (f := f) (by rwa [e])
    (by rwa [e]) (by rwa [e]) i
  rw [e] at d
  exact d.unique ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt _ a)

def related {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : V → E) (F : E → E) (Y : V → V) (z : V) :=
  ∀ᶠ x in 𝓝 z, F (Q x) = fderiv ℝ Q x (Y x)

theorem induced (ho : ∀ i, IsSelfAdjoint (o i)) (law : LieLaw o 1 c)
    (reg : ContDiff ℝ ∞ C.Ψ) (inside : ‖encode C z‖ < 1)
    {H : V → ℝ} {Y : V → V} (ham : ∀ᶠ x in 𝓝 z, hamilton C H Y x)
    {f : Test ι} (rep : Represents C o f H z) :
    related (embed C o) (velocity (scaled n c) f) Y z := by
  have h : Continuous (encode C) := C.smooth.continuous.comp C.T.continuous
  filter_upwards [ham,regularNear C rep,h.norm.continuousAt.eventually (gt_mem_nhds inside)]
    with x hx g a
  exact push C ho law reg a hx.1 hx.2 g

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : V → E} {F G : E → E} {Y Z : V → V}

theorem differential (h : related Q F Y z) (q : ContDiffAt ℝ 2 Q z)
    (df : DifferentiableAt ℝ F (Q z)) (dy : DifferentiableAt ℝ Y z) (v : V) :
    fderiv ℝ F (Q z) (fderiv ℝ Q z v) =
      fderiv ℝ Q z (fderiv ℝ Y z v) + fderiv ℝ (fderiv ℝ Q) z v (Y z) := by
  have d := q.differentiableAt (by norm_num)
  have b := (q.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have l := df.hasFDerivAt.comp z d.hasFDerivAt
  have r := b.hasFDerivAt.clm_apply dy.hasFDerivAt
  exact DFunLike.congr_fun (l.unique (r.congr_of_eventuallyEq h)) v

def commutator (F G : V → V) (x : V) := fderiv ℝ G x (F x) - fderiv ℝ F x (G x)

theorem natural (h : related Q F Y z) (k : related Q G Z z) (q : ContDiffAt ℝ 2 Q z)
    (df : DifferentiableAt ℝ F (Q z)) (dy : DifferentiableAt ℝ Y z)
    (dg : DifferentiableAt ℝ G (Q z)) (dz : DifferentiableAt ℝ Z z) :
    commutator F G (Q z) = fderiv ℝ Q z (commutator Y Z z) := by
  rw [commutator,commutator,show F (Q z) = _ from h.self_of_nhds,
    show G (Q z) = _ from k.self_of_nhds,differential k q dg dz,differential h q df dy,
    (q.isSymmSndFDerivAt (by norm_num)).eq (Y z) (Z z),map_sub]
  abel

end Gravity.ClockLie
