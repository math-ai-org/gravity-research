module
public import Gravity.TorusOrthogonal
public import Gravity.TorusSmoothDensity

/-! Smooth frame coordinates on the region with spacelike spatial
pivots and negative normal Schur complement. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusTetrad
open TorusFrame TorusCoordinates TorusPivot TorusOrthogonal HarmonicJets
open TorusLocal (metric)
open Filter
open scoped Matrix ContDiff Topology

def Smooth (F : Components → Mat) (v : Components) :=
  ∀ i j, ContDiffAt ℝ ∞ (fun w => F w i j) v

variable {F G : Components → Mat} {v : Components} {i : Index}

theorem product (a : Smooth F v) (b : Smooth G v) : Smooth (fun w => F w * G w) v := by
  intro k l
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun j _ => (a k j).mul (b j l)

theorem transpose (a : Smooth F v) : Smooth (fun w => (F w)ᵀ) v := fun k l => a l k

theorem pivot (a : Smooth F v) (p : Valid (F v) i) : Smooth (fun w => step (F w) i) v := by
  intro k l
  have c : ContDiffAt ℝ ∞ (fun w => factor (F w) i k) v := by
    by_cases b : k = i
    · simp only [factor,b,ite_true]
      have d : ContDiffAt ℝ ∞ (fun w => sign i * F w i i) v := contDiffAt_const.mul (a i i)
      exact ((d.sqrt (ne_of_gt p)).inv (ne_of_gt (Real.sqrt_pos.mpr p))).sub contDiffAt_const
    · simp only [factor,ite_eq_right b]
      exact ((a k i).div (a i i) (nz p)).neg
  by_cases h : i = l
  · simp only [step,Matrix.add_apply,Matrix.of_apply,ite_eq_left h]
    exact contDiffAt_const.add c
  · simp only [step,Matrix.add_apply,Matrix.of_apply,ite_eq_right h]
    exact contDiffAt_const

theorem update (a : Smooth F v) (p : Valid (F v) i) :
    Smooth (fun w => TorusPivot.next (F w) i) v :=
  product (product (pivot a p) a) (transpose (pivot a p))

theorem nearby (a : Smooth F v) (p : Valid (F v) i) :
    ∀ᶠ w in 𝓝 v, Valid (F w) i :=
  (continuousAt_const.mul (a i i).continuousAt).eventually (lt_mem_nhds p)

theorem entries (v : Components) : Smooth TorusLocal.metric v := by
  intro k l
  simp only [TorusLocal.metric,Matrix.add_apply,Matrix.of_apply,raw,LinearMap.coe_mk,AddHom.coe_mk]
  fun_prop

theorem symmetry (v : Components) : Symmetric (TorusLocal.metric v) := by
  intro a b
  have e : η a b = η b a := by by_cases eq : a = b <;> simp [η,eq,Ne.symm]
  simp only [TorusLocal.metric,Matrix.add_apply,Matrix.of_apply,e,sym v a b]

def chart (v : Components) := Domain (TorusLocal.metric v)
def localFrame (v : Components) := tetrad (TorusLocal.metric v)

theorem regular (h : chart v) :
    (∀ᶠ w in 𝓝 v, chart w) ∧ TorusSmoothDensity.SmoothAt localFrame v := by
  have a := entries v
  have b : Smooth (fun w => first (TorusLocal.metric w)) v := update a h.one
  have c : Smooth (fun w => second (TorusLocal.metric w)) v := update b h.two
  have d : Smooth (fun w => third (TorusLocal.metric w)) v := update c h.three
  have r : ∀ᶠ w in 𝓝 v, chart w := by
    filter_upwards [nearby a h.one,nearby b h.two,nearby c h.three,nearby d h.normal]
      with w h₁ h₂ h₃ h₀
    exact ⟨h₁,h₂,h₃,h₀⟩
  have e : Smooth (fun w => basis (TorusLocal.metric w)) v :=
    product (pivot d h.normal) (product (pivot c h.three) (product (pivot b h.two)
      (product (pivot a h.one) (G := fun _ => 1) fun _ _ => contDiffAt_const)))
  have f : Smooth (fun w => coframe (TorusLocal.metric w)) v :=
    product (product a (transpose e)) (G := fun _ => Matrix.of η) fun _ _ => contDiffAt_const
  refine ⟨r,fun k l => (e k l).congr_of_eventuallyEq ?_,fun k l => (f k l).congr_of_eventuallyEq ?_⟩
  · filter_upwards [r] with w hw
    simp only [localFrame,(value hw (symmetry w)).1]
  · filter_upwards [r] with w hw
    simp only [localFrame,(value hw (symmetry w)).2]

theorem flat : chart 0 := by
  have e : TorusLocal.metric 0 = Matrix.of η := by
    ext i j
    simp [TorusLocal.metric]
  rw [chart,e]
  exact TorusOrthogonal.flat

end Gravity.TorusTetrad
