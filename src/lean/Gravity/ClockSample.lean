module
public import Gravity.ClockSobolevModes

/-! Sampled columns, with the same weights in the spin phase space
and in the comparison Hilbert space. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockQuadratureTime
open Set Filter Topology MeasureTheory
open Matrix
open ClockBoson hiding energy
open scoped ComplexConjugate ComplexInnerProductSpace Matrix
variable {α κ : Type} [Fintype α] [Fintype κ] {a b : ℝ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
open ClockHilbert

variable (d : Nodes a b)

abbrev count (κ : Type) [Fintype κ] := Fintype.card (Fin d.m × κ)

def tag (κ : Type) [Fintype κ] : Fin (count d κ) ≃ Fin d.m × κ := (Fintype.equivFin _).symm

def sampled (g : κ → ℝ → α → ℝ) : Matrix α (Fin (count d κ)) ℂ :=
  Matrix.of fun i j => columns d g i (tag d κ j)

omit [Fintype α] in
theorem sampledReal (g : κ → ℝ → α → ℝ) : (sampled d g)ᴴ = (sampled d g)ᵀ := by
  ext
  simp [sampled,columns]

theorem indexed {σ ι P : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    [TopologicalSpace P] (W : Device σ ι P) (hab : a ≤ b) {p : κ → P} (basis : tested W p a b)
    (eq : ∀ i j, exactOn d (gram (paths W a b p) i j)) :
    represents W (sampled d (paths W a b p)) a b := by
  intro u hu z t ht
  obtain ⟨s,hs,q,v,g,h,k,l⟩ := representation W hab basis eq u hu z t ht
  refine ⟨s,hs,q,v,g,h,k,l.trans_eq ?_⟩
  exact (Equiv.sum_comp (tag d (κ × Bool))
    (fun j => ‖∑ i, z i * columns d (paths W a b p) i j‖^2)).symm

def vector (x : κ → ℝ → F) (j : Fin (count d κ)) :=
  let k := tag d κ j
  (Real.sqrt (d.w k.1) : ℂ) • x k.2 (d.t k.1)

theorem energyEq (x : κ → ℝ → F) :
    energy (vector d x) = ∑ j, d.w j * ∑ k, ‖x k (d.t j)‖^2 := by
  rw [energy]
  have h := Equiv.sum_comp (tag d κ) (fun k =>
    ‖(Real.sqrt (d.w k.1) : ℂ) • x k.2 (d.t k.1)‖^2)
  exact h.trans (by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (d.nonneg j)])

def form (B : Matrix α α ℂ) (u v : α → ℝ) :=
  Complex.I * (∑ k, (∑ i, (u i : ℂ) * B i k) * (v k : ℂ))

theorem pairing {g : κ → ℝ → α → ℝ} {x : κ → ℝ → F}
    (J : Matrix α α ℂ) (B : F →ₗ[ℂ] F)
    (h : ∀ i j s t, s ∈ Icc a b → t ∈ Icc a b →
      form J (g i s) (g j t) = ⟪x i s,B (x j t)⟫)
    (i j : Fin (count d κ)) :
    Complex.I * ((sampled d g)ᴴ * J * sampled d g) i j =
      ⟪vector d x i,B (vector d x j)⟫ := by
  let u := tag d κ i
  let v := tag d κ j
  have e := h u.2 v.2 _ _ (d.inside u.1) (d.inside v.1)
  simp only [vector,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  rw [← e]
  simp only [Matrix.mul_apply, sampled, columns, Matrix.of_apply, Matrix.conjTranspose_apply,
    Complex.star_def,map_mul,Complex.conj_ofReal,form,Finset.sum_mul,Finset.mul_sum,u,v]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem isotropic {y : κ → ℝ → F} (B : F →ₗ[ℂ] F)
    (h : ∀ i j s t, s ∈ Icc a b → t ∈ Icc a b → ⟪y i s,B (y j t)⟫ = 0)
    (i j : Fin (count d κ)) : ⟪vector d y i,B (vector d y j)⟫ = 0 := by
  simp only [vector,map_smul,inner_smul_left,inner_smul_right,
    h _ _ _ _ (d.inside _) (d.inside _),mul_zero]

theorem difference (x y : κ → ℝ → F)
    (h : exactOn d (fun t => ∑ i, ‖x i t - y i t‖^2)) :
    energy (fun i => vector d x i - vector d y i) =
      ∫ t, ∑ i, ‖x i t - y i t‖^2 ∂measure a b := by
  rw [h,← energyEq d (fun i t => x i t - y i t)]
  simp only [energy,vector,smul_sub]

end Gravity.ClockQuadratureTime
