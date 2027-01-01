module
public import Gravity.ClockLocalTests

/-! Smooth periodic bumps supported inside an arbitrary open
neighborhood, constructed from the three coordinate characters. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockStatic
open Filter Set Topology MeasureTheory
open TorusModes TorusParseval TorusProfiles TorusFrame TorusContinuous
open TorusRegularPath (Smooth orbit)
open ScalarLocalization (Patch)
open scoped ContDiff
variable {U : Set Torus} {f : Profile}
open TorusCharacters UnitAddTorus Metric
open TorusWave (Axis)

def distProfile (x : Torus) : Profile :=
  ∑ i : Axis, ((real (mode i) - ContinuousMap.const Torus (real (mode i) x))^2 +
    (imag (mode i) - ContinuousMap.const Torus (imag (mode i) x))^2)

theorem atCenter (x : Torus) : distProfile x x = 0 := by
  simp [distProfile,sum_apply]

theorem separates {x y : Torus} (e : distProfile x y = 0) : y = x := by
  simp only [distProfile,sum_apply,add_apply,
    pow_apply,sub_apply,ContinuousMap.const_apply] at e
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp e i
    (Finset.mem_univ _)
  have a := sq_nonneg (real (mode i) y - real (mode i) x)
  have b := sq_nonneg (imag (mode i) y - imag (mode i) x)
  have r : mFourier (mode i) y = mFourier (mode i) x := by
    apply Complex.ext
    · change real (mode i) y = real (mode i) x
      nlinarith
    · change imag (mode i) y = imag (mode i) x
      nlinarith
  rw [mode,mFourier_single,mFourier_single,AddCircle.fourier_one,AddCircle.fourier_one] at r
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext r)

theorem distTest (x : Torus) : Test (distProfile x) := by
  have k : translate (distProfile x) = fun w => ∑ i : Axis,
      ((translate (real (mode i)) w - ContinuousMap.const Torus (real (mode i) x))^2 +
      (translate (imag (mode i)) w - ContinuousMap.const Torus (imag (mode i) x))^2) := by
    ext w z
    simp [distProfile,translate,sum_apply]
  rw [Test,k]
  exact ContDiffAt.sum fun i _ => (((realTest (mode i)).sub contDiffAt_const).pow 2).add
    (((imagTest (mode i)).sub contDiffAt_const).pow 2)

theorem bump {x : Torus} (op : IsOpen U) (hx : x ∈ U) :
    ∃ f : Profile, Test f ∧ tsupport f ⊆ U ∧ (∀ y, 0 ≤ f y) ∧ f x = 1 := by
  have a := (isClosed_compl_iff.mpr op).isCompact.image (distProfile x).continuous
  have b : (0:ℝ) ∉ distProfile x '' Uᶜ := by
    rintro ⟨y,hy,k⟩
    exact hy ((separates k).symm ▸ hx)
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (a.isClosed.isOpen_compl.mem_nhds b)
  let g : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f : Profile := ⟨fun z => g (distProfile x z),by fun_prop⟩
  refine ⟨f,?_,?_,fun y => g.nonneg,?_⟩
  · have eq : translate f = TorusComposition.compose g ∘ translate (distProfile x) := by
      ext w z
      rw [Function.comp_apply,TorusComposition.value (fun _ => g.continuous.continuousAt)]
      rfl
    rw [Test,eq]
    exact (TorusComposition.smooth (fun _ => g.contDiff.contDiffAt)).comp 0 (distTest x)
  · apply (closure_minimal (t := distProfile x ⁻¹' closedBall 0 r) _
      (isClosed_closedBall.preimage (distProfile x).continuous)).trans
    · exact fun y h => by
        by_contra l
        exact sub h ⟨y,l,rfl⟩
    intro y hy
    have t : distProfile x y ∈ tsupport g := subset_closure (show g (distProfile x y) ≠ 0 from hy)
    rw [g.tsupport_eq] at t
    exact t
  change g (distProfile x x) = 1
  rw [atCenter]
  exact g.eventuallyEq_one.self_of_nhds

end Gravity.ClockStatic
