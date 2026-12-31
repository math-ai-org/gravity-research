module
public import Gravity.TorusSpinAxes

noncomputable section
@[expose] public section
namespace Gravity.TorusSpinEncoder
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


open TorusSpinAxes TorusSpinBasis TorusSpinRow TorusCalibration TorusScheme
open TorusModes
variable {m : ℕ} {g : ℝ}

def P (j : Active m) (b : Bool) := EuclideanSpace.basisFun (Alphabet m) ℂ (index m (some (b,j)))

def main (g : ℝ) (j : Active m) (z : ℂ) :=
  Complex.mk ((profile g).a m j.val * z.re) ((profile g).b m j.val * z.im)

def aux (g : ℝ) (j : Active m) (z : ℂ) : ℂ :=
  ((profile g).l m j.val * z.im : ℝ)

theorem localForm {C : Chart (Modes m) (Alphabet m) (SpinContinuum.rows m)}
    (a : SpinAtlas.Columns C ((profile g).a m) ((profile g).b m) ((profile g).l m))
    (j : Active m) : ∀ᶠ z : ℂ in 𝓝 0, encode C (z • slot j) =
      main g j z • P j false + aux g j z • P j true := by
  have f : Tendsto (fun z : ℂ => z • slot j) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℂ => z • slot j) by fun_prop).tendsto 0
  filter_upwards [f.eventually a] with z hz
  rw [hz]
  classical
  refine PiLp.ext ?_
  rintro ⟨b,l⟩
  have front (v : Row (SpinStretch.Slots (low m) (Fin (extra m)))) (i) :
      SpinCompact.incl v (false,i) = v i := rfl
  have back (v : Row (SpinStretch.Slots (low m) (Fin (extra m)))) (i) :
      SpinCompact.incl v (true,i) = 0 := rfl
  cases b
  · rw [front]
    rcases l with _|⟨⟨b,k⟩|t⟩
    · simp [P,EuclideanSpace.basisFun_apply,index]
    · cases b <;> by_cases e : k = j.val <;>
        simp [P,EuclideanSpace.basisFun_apply,index,slot,e,
          main,aux]
      rfl
    simp [P,EuclideanSpace.basisFun_apply,index]
  rw [back]
  simp [P,EuclideanSpace.basisFun_apply,index]

theorem near (hg : g ≠ 0) (j : Active m) :
    letI := setup hg
    ∀ᶠ z : ℂ in 𝓝 0, encode (chart m) (z • channel j) =
      main g j z • P j false + aux g j z • P j true := by
  let inst := setup hg
  filter_upwards [localForm (C := (atlas m).chart) (g := g) (atlas m).near j] with z hz
  change encode (atlas m).chart ((axes m).symm (z • channel j)) = _
  rw [← axis j,map_smul,LinearIsometryEquiv.symm_apply_apply]
  exact hz

end Gravity.TorusSpinEncoder
