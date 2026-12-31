module
public import Gravity.TorusSpinBasis
public import Gravity.TorusPolarized

noncomputable section
@[expose] public section
namespace Gravity.TorusSpinAxes
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


open TorusSpinRow TorusPolarized TorusModes
variable {m : ℕ}

def channel (j : Active m) : Modes m :=
  WithLp.toLp 2 fun l =>
    if l.val.1 = j.val.val.1 then (value j.val.val.1 (sector j) l.val.2 : ℂ) else 0

def fiber (j : Active m) (i : Fin 11) : low m := ⟨(j.val.val.1,i),j.val.property⟩

theorem gram (j k : Active m) :
    ⟪channel j,channel k⟫ = if j = k then 1 else 0 := by
  rw [PiLp.inner_apply]
  let f := fun i : Fin 11 => inner ℂ (channel j (fiber j i)) (channel k (fiber j i))
  have inj : Function.Injective (fiber j) :=
    fun _ _ e => congrArg (fun l : low m => l.val.2) e
  rw [← Fintype.sum_of_injective (fiber j) inj f _ ?_ (fun _ => rfl)]
  · by_cases a : j.val.val.1 = k.val.val.1
    · have z : sector j = sector k ↔ j = k :=
        ⟨fun h => (same h).mp a,fun h => congrArg sector h⟩
      have eq := congrArg Complex.ofReal (TorusPolarized.orthonormal k.val.val.1 (sector j) (sector k))
      simp only [f,channel,fiber,WithLp.ofLp_toLp,a,ite_true,RCLike.inner_apply,
        Complex.conj_ofReal,mul_comm]
      simpa [z,mul_comm,apply_ite Complex.ofReal] using eq
    have n : j ≠ k := fun h => a (congrArg (fun i : Active m => i.val.val.1) h)
    simp [f,channel,fiber,a,n]
  intro l hl
  have h : l.val.1 ≠ j.val.val.1 := fun e =>
    hl ⟨l.val.2,Subtype.ext (Prod.ext e.symm rfl)⟩
  simp [channel,h]

def slot (j : Active m) := EuclideanSpace.basisFun (low m) ℂ j.val

theorem rotate (m : ℕ) : ∃ U : Modes m ≃ₗᵢ[ℂ] Modes m,
    ∀ j : Active m, U (slot j) = channel j :=
  SpinBasis.rotate ((EuclideanSpace.basisFun (low m) ℂ).orthonormal.comp
    Subtype.val (Subtype.val_injective)) (orthonormal_iff_ite.mpr gram)

def axes (m : ℕ) := Classical.choose (rotate m)
theorem axis (j : Active m) : axes m (slot j) = channel j :=
  Classical.choose_spec (rotate m) j

@[implicit_reducible] def setup {g : ℝ} (hg : g ≠ 0) :
    TorusScheme.Coding (TorusCalibration.profile g) :=
  TorusCalibration.coding TorusSpinBasis.extra axes hg

end Gravity.TorusSpinAxes
