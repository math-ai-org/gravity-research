module
public import Gravity.TorusSmoothLift
public import Gravity.TorusSpacetime

noncomputable section
@[expose] public section
namespace Gravity.TorusPointwise
open TorusSmoothFamily TorusParseval TorusSpacetime TorusShift Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


def Smooth (I : Set ℝ) (X : TorusSpacetime.Field) := ∀ t ∈ I, ∀ z : Torus,
  ContDiffAt ℝ ∞ (fun p : Point => X p.1 (z + displacement p.2)) (t,0)

theorem equivalence (I : Set ℝ) (X : TorusSpacetime.Field) : Smooth I X ↔ TorusSpacetime.Smooth I X := by
  let f := fun (z : Torus) (p : Point) => X p.1 (z + displacement p.2)
  have a : Compatible f := by
    intro z w p
    have e : displacement (p.2 + w) = displacement p.2 + displacement w := by
      funext i
      simp [displacement]
    simp only [f,Prod.fst_add,Prod.snd_add,add_zero,e]
    rw [add_assoc,add_comm (displacement w)]
  have v : collect f = shifted X := by
    funext p
    apply ContinuousMap.ext
    intro z
    exact ContinuousMap.mkD_apply_of_continuous (f := fun z => f z p)
      (by unfold f;fun_prop)
  constructor
  · intro h t ht
    rw [← v]
    exact TorusSmoothLift.smooth a (h t ht)
  intro h t ht z
  exact (ContinuousMap.evalCLM ℝ (M := TorusFrame.Components) z).contDiff.contDiffAt.comp
    (t,0) (h t ht)

end Gravity.TorusPointwise
