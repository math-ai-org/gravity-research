module
public import Gravity.GraphStencil

/-! The six independent spatial components at each site. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphSites
open GraphDirections GraphStencil GraphLog GraphCoordinates GraphRank
open scoped Matrix.Norms.Operator
open scoped ContDiff Matrix Topology

abbrev Axis (ι : Type) := ι × Fin 6
abbrev Values (ι : Type) := Axis ι → ℝ
def sym (x : Fin 6 → ℝ) : Space :=
  !![x 0,x 3,x 4; x 3,x 1,x 5; x 4,x 5,x 2]
def six (M : Space) : Fin 6 → ℝ := ![M 0 0,M 1 1,M 2 2,M 0 1,M 0 2,M 1 2]
def pairs (M : Space) : Fin 6 → ℝ := ![M 0 0,M 1 1,M 2 2,M 0 1 + M 1 0,
    M 0 2 + M 2 0,M 1 2 + M 2 1]

theorem pairing (M : Space) (v : Fin 6 → ℝ) :
    pairs M ⬝ᵥ v = ∑ i, ∑ j, M i j * sym v i j := by
  simp [pairs,dotProduct,Fin.sum_univ_six,Fin.sum_univ_three,sym]
  ring

theorem symmetric (v : Fin 6 → ℝ) : (sym v).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem left (v : Fin 6 → ℝ) : six (sym v) = v := by
  funext i; fin_cases i <;> rfl

theorem right {M : Space} (s : M.IsSymm) : sym (six M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym,six,s.apply 0 1,s.apply 0 2,s.apply 1 2]

theorem sixSmooth : ContDiff ℝ ∞ six := by
  apply contDiff_pi.mpr
  have e (M : Space) (i j : Fin 3) : M i j = entry i j M := rfl
  intro i; fin_cases i <;> simp [six,e] <;> fun_prop

theorem pairSmooth : ContDiff ℝ ∞ pairs := by
  have e (M : Space) (i j : Fin 3) : M i j = entry i j M := rfl
  apply contDiff_pi.mpr
  intro i; fin_cases i <;> simp [pairs,e] <;> fun_prop

variable {ι : Type} [Fintype ι]
def site (q : Values ι) (i : ι) := sym fun k => q (i,k)
def inverse (q : Values ι) (i : ι) := (site q i)⁻¹

theorem siteSmooth (q : Values ι) (i : ι) :
    ContDiffAt ℝ ∞ (fun v => site v i) q := by
  apply matrix
  intro j k; fin_cases j <;> fin_cases k <;> simp [site,sym] <;> fun_prop

def Regular (F : Stencil) (q : Values ι) :=
  ∀ i, IsUnit (site q i) ∧ Good F (inverse q i)

theorem invSmooth {q : Values ι} {i : ι} (h : IsUnit (site q i)) :
    ContDiffAt ℝ ∞ (fun v => inverse v i) q :=
  (smoothInv h).comp q (f := fun v => site v i) (siteSmooth q i)

theorem coeffSmooth {q : Values ι} {F : Stencil} (h : Regular F q)
    (i : ι) {v : Z} (hv : v ∈ F.D) :
    ContDiffAt ℝ ∞ (fun y => F.c v (inverse y i)) q :=
  ((h i).2.1 v hv).2.comp q (f := fun y => inverse y i) (invSmooth (h i).1)

theorem range {q : Values ι} {F : Stencil}
    (h : ∀ i, IsUnit (site q i) ∧ ∀ᶠ M in 𝓝 (inverse q i), Good F M) :
    ∀ᶠ y in 𝓝 q, Regular F y := by
  apply Filter.eventually_all.mpr
  intro i
  have a := (siteSmooth q i).continuousAt
  have b := (invSmooth (h i).1).continuousAt
  have u : ∀ᶠ y in 𝓝 q, IsUnit (site y i) :=
    a (Units.isOpen.mem_nhds (h i).1)
  exact u.and (b.eventually (h i).2)

end Gravity.GraphSites
