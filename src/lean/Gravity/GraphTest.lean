module
public import Gravity.GraphPeriodic

/-! The finite differences converge in physical coordinates.
All-pairs background edges have a uniformly vanishing row sum. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphTest
open GraphDirections GraphNetwork GraphPeriodic GraphStencil Filter
open TorusParseval (Torus)
open TorusShift (displacement)
open ScalarLocalization (Patch)
open scoped Matrix.Norms.Operator
open scoped Topology

abbrev Test := Torus → ℝ
def localize (f : Test) (x : Torus) (u : Patch) := f (x + displacement u)
def grad (f : Test) (x : Torus) : V :=
  fun i => fderiv ℝ (localize f x) 0 (TorusGenerator.axis i)
def slopeAt (f : Test) (x : Torus) (v : Z) := real v ⬝ᵥ grad f x
def quotient (f : Test) (x : Torus) (v : Z) (n : ℕ) :=
  (f (near x v (spacing n)) - f x) / spacing n

theorem minus (f : Test) (x : Torus) (v : Z) :
    slopeAt f x (-v) = -slopeAt f x v := by
  have e : real (-v) = -real v := by ext; simp [real]
  rw [slopeAt,e,neg_dotProduct,slopeAt]

theorem center (x : Torus) (v : Z) : near x v 0 = x := by
  rw [near,zero_smul,show displacement 0 = 0 from rfl,add_zero]

theorem approach (x : Torus) (v : Z) :
    Tendsto (fun n => near x v (spacing n)) atTop (𝓝 x) := by
  have c : Continuous displacement := continuous_pi fun i =>
    (AddCircle.continuous_mk' (1:ℝ)).comp (PiLp.continuous_apply 2 _ i)
  have d : Continuous (near x v) := continuous_const.add
    (c.comp (continuous_id.smul continuous_const))
  simpa only [center,Function.comp_def] using! (d.tendsto 0).comp refineGrid

theorem difference {f : Test} {x : Torus} (df : DifferentiableAt ℝ (localize f x) 0) (v : Z) :
    Tendsto (quotient f x v) atTop (𝓝 (slopeAt f x v)) := by
  have e : fderiv ℝ (localize f x) 0 (tangent v) = slopeAt f x v := by
    simp [tangent,map_sum,slopeAt,grad,dotProduct]
  have d : HasDerivAt (fun t => f (near x v t)) (slopeAt f x v) 0 := by
    rw [← e]
    have u : HasDerivAt (fun t : ℝ => t • tangent v) (tangent v) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const (tangent v)
    apply HasFDerivAt.comp_hasDerivAt 0 (l := localize f x) _ u
    simp only [zero_smul]
    exact df.hasFDerivAt
  have t : Tendsto spacing atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨refineGrid,Eventually.of_forall fun n => (mesh n).pos.ne'⟩
  simpa only [Function.comp_def,slope_def_field,center,sub_zero,quotient] using!
    (hasDerivAt_iff_tendsto_slope.mp d).comp t

def ambient (f : Test) (x : Torus) (n : ℕ) :=
  GraphNetwork.floor (mesh n) * ∑ j, f (point n x j)

theorem vanish {f : Test} (h : Continuous f) (x : Torus) :
    Tendsto (ambient f x) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  apply squeeze_zero_norm (a := fun n => spacing n ^ 4 * C)
  · intro n
    have p : 0 < GraphLog.size (Node n) := by
      let : Nonempty (Node n) := ⟨zero n⟩
      unfold GraphLog.size; positivity
    have b : 0 ≤ GraphNetwork.floor (mesh n) :=
      div_nonneg (by positivity) p.le
    rw [ambient,norm_mul,Real.norm_of_nonneg b]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) b).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (fun i _ => hC (point n x i) (Set.mem_univ _))) b).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,GraphNetwork.floor]
    change spacing n ^ 4 / GraphLog.size (Node n) * (GraphLog.size (Node n) * C) ≤ _
    rw [← mul_assoc,div_mul_cancel₀ _ p.ne']
  · simpa using! (refineGrid.pow 4).mul_const C

def contract (X : Space) (u v : V) := ∑ i, ∑ j, X i j * u i * v j

theorem tensor {X : Space} {F : Stencil} (g : Good F X) (s : X.IsSymm)
    (f h : Test) (x : Torus) :
    (∑ v ∈ F.D, F.c v X * slopeAt f x v * slopeAt h x v) =
      contract X (grad f x) (grad h x) := by
  conv_rhs => rw [← g.2 s]
  simp only [contract,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := F.D)]
  apply Finset.sum_congr rfl
  intro v _
  simp only [slopeAt,dotProduct,outer,Matrix.vecMulVec_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Gravity.GraphTest
