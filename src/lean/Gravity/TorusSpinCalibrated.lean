module
public import Gravity.TorusSpinEncoder
public import Gravity.TorusSpinPauli

noncomputable section
@[expose] public section
namespace Gravity.TorusSpinCalibrated
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


open TorusSpinAxes TorusSpinBasis TorusSpinRow TorusSpinEncoder
open TorusModes TorusSpinColumns TorusCalibration TorusScheme SpinContinuum
variable {m : ℕ} {g : ℝ}

theorem state (g : ℝ) (j : Active m) (z : ℂ) :
    TorusSpinRow.row j ((z.re : ℂ) • position g j.val + (z.im : ℂ) • momentum g j.val) =
      main g j z • frame m (some (false,j)) + aux g j z • frame m (some (true,j)) := by
  have e : main g j z = ((profile g).a m j.val : ℂ) * z.re +
      Complex.I * (profile g).b m j.val * z.im := by
    apply Complex.ext <;> simp [main]
  rw [frame,frame,← TorusSpinPauli.linear]
  apply congrArg (TorusSpinRow.row j)
  rw [first,second g _ j.property,e,aux,Complex.ofReal_mul]
  change _ = _ • TorusSpinModes.one j.val + _ • TorusSpinModes.two j.val
  module

def Realizes (hg : g ≠ 0) (m : ℕ) :=
  letI := setup hg
  ∃ U : Row (Alphabet m) ≃ₗᵢ[ℂ] Row (Book m),
    U (chart m).e = store m (base m) ∧
    ∀ j : Active m, ∀ᶠ z : ℂ in 𝓝 0, U (encode (chart m) (z • channel j)) =
      store m (TorusSpinRow.row j
        ((z.re : ℂ) • position g j.val + (z.im : ℂ) • momentum g j.val))

theorem realize (hg : g ≠ 0) (m : ℕ) : Realizes hg m := by
  let inst := setup hg
  obtain ⟨U,h⟩ := unitary m
  refine ⟨U,?_,fun j => ?_⟩
  · have a : (chart m).e = EuclideanSpace.basisFun (Alphabet m) ℂ (index m none) :=
      (atlas m).vector.trans (reference m)
    exact (congrArg U a).trans (h none)
  filter_upwards [near hg j] with z hz
  refine (congrArg U hz).trans ?_
  have f (b : Bool) : U (P j b) = _ := h (some (b,j))
  rw [state,map_add,map_smul,map_smul,f,f,map_add,map_smul,map_smul]


open SpinMatch SpinRecord SpinSigns TorusSamples TorusSpinPauli

structure Calibration (hg : g ≠ 0) (m : ℕ) : Prop where
  size : Fintype.card (Alphabet m) = 2^bits m
  distribution : ∀ (a d : Bool) (i : Axis) (v : Grid m → Bool) (l : Edge (Grid m)),
    l.1 = i → ∀ u, (1/2 : ℝ) * coin (bias (steps m) a (some (i,d)) v l) u =
      1/4 * (1 + 12*(1/48) * sign d * sign a * sign (v (vertex (steps m) d l)) * sign u)
  directions : ∀ j : Active m, ∀ r b, momentum g j.val (r,b) =
      ((scale g j.val * readEdge j.val r : ℝ) : ℂ) * sigma₂ (ref (steps m)) (r,b)
  sign : ∀ j : Active m, ⟪position g j.val,momentum g j.val⟫ = Complex.I / (2 * (rows m : ℂ))
  columns : Realizes hg m
  modes : Orthonormal ℂ (channel (m := m))
  polarization : ∀ k : TorusScreen.Wave, ∀ b : Bool,
    TorusPolarized.pol (-k) b = TorusPolarized.pol k b ∧
    (∀ i j, TorusPolarized.pol k b i j = TorusPolarized.pol k b j i) ∧
    (∑ i, TorusPolarized.pol k b i i) = 0 ∧
    ∀ i, TorusPolarized.pol k b i ⬝ᵥ TorusScreen.vector k = 0

theorem calibration (hg : g ≠ 0) (m : ℕ) : Calibration hg m := by
  refine ⟨card m,fun a d i => SpinMatch.equation (steps m) a i d,
    fun j => pauli g j.val,fun j => TorusSpinColumns.pair g _ hg j.property,
    realize hg m,orthonormal_iff_ite.mpr TorusSpinAxes.gram,fun k b =>
    ⟨?_,TorusPolarized.symmetry k b,TorusPolarized.tr k b,TorusPolarized.transverse k b⟩⟩
  simp only [TorusPolarized.pol,TorusScreen.opposite]

end Gravity.TorusSpinCalibrated
