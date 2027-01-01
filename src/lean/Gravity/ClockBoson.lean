module
public import Gravity.ClockReplica
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Algebraic Fock space. All unbounded operators below are linear on
the finite occupation span. No assumption on a common analytic domain is needed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

abbrev Full (σ : Type) := lp (fun _ : Index σ => ℂ) 2

def single (n : Index σ) : Full σ := lp.single 2 n 1
def finite (σ : Type) [Fintype σ] [DecidableEq σ] :=
  Submodule.span ℂ (Set.range (single (σ := σ)))

omit [DecidableEq σ] in
theorem orthogonal : Orthonormal ℂ (single (σ := σ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [single, lp.inner_single_left, single]
  by_cases h : i = j
  · subst j; simp
  · simp [h, lp.single_apply_ne _ _ _ h]

abbrev Vec (σ : Type) [Fintype σ] [DecidableEq σ] := ↥(finite σ)

def ketBasis : Basis (Index σ) ℂ (Vec σ) := Basis.span orthogonal.linearIndependent

def amplitudes : Vec σ →ₗ[ℂ] Amplitudes σ where
  toFun v := (v.val : Index σ → ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinate (n : Index σ) : amplitudes (ketBasis n) = basis n := by
  have e : (ketBasis n).val = single n := congrArg Subtype.val (Basis.span_apply _ _)
  funext m
  change (ketBasis n).val m = _
  rw [e, single]
  by_cases h : m = n
  · subst m; simp [basis]
  · simp [basis, Ne.symm h, lp.single_apply_ne _ _ _ h]

theorem overlap (v w : Vec σ) : ⟪v,w⟫ = pairing (amplitudes v) (amplitudes w) := by
  change (∑' n, ⟪v.val n, w.val n⟫) = _
  unfold pairing
  apply tsum_congr
  intro n
  change ⟪v.val n, w.val n⟫ = star (v.val n) * w.val n
  rw [RCLike.inner_apply, mul_comm]
  rfl

theorem get (n : Index σ) (v : Vec σ) : ⟪ketBasis n, v⟫ = amplitudes v n := by
  have e : (ketBasis n).val = single n := congrArg Subtype.val (Basis.span_apply _ _)
  change ⟪(ketBasis n).val, v.val⟫ = v.val n
  rw [e, single, lp.inner_single_left]
  simp

theorem finiteInduction {P : Vec σ → Prop} (ket : ∀ n, P (ketBasis n)) (zero : P 0)
    (add : ∀ v w, P v → P w → P (v+w)) (smul : ∀ c : ℂ, ∀ v, P v → P (c • v))
    (v : Vec σ) : P v := by
  have h : v ∈ Submodule.span ℂ (Set.range ketBasis) := by rw [Basis.span_eq]; trivial
  induction h using Submodule.span_induction with
  | mem _ e => obtain ⟨n,rfl⟩ := e; exact ket n
  | zero => exact zero
  | add _ _ _ _ i j => exact add _ _ i j
  | smul _ _ _ i => exact smul _ _ i

theorem realize (v : Vec σ) : ∃ u, Tracks u (amplitudes v) := by
  induction v using finiteInduction with
  | ket n => exact ⟨atom n, by rw [coordinate]; exact Tracks.ket n⟩
  | zero => exact ⟨0, by rw [map_zero]; exact Tracks.zero⟩
  | add _ _ i j =>
    obtain ⟨u,h⟩ := i
    obtain ⟨v,k⟩ := j
    exact ⟨u+v, by rw [map_add]; exact h.add k⟩
  | smul c _ i =>
    obtain ⟨u,h⟩ := i
    exact ⟨fun N => c • u N, by rw [map_smul]; exact h.scale tendsto_const_nhds⟩

def up (i : σ) : Module.End ℂ (Vec σ) :=
  ketBasis.constr ℂ (fun m => (Real.sqrt ((m i:ℝ)+1) : ℂ) • ketBasis (raise i m))

def down (i : σ) : Module.End ℂ (Vec σ) :=
  ketBasis.constr ℂ (fun m => (Real.sqrt (m i) : ℂ) • ketBasis (lower i m))

theorem upKet (i : σ) (m : Index σ) :
    up i (ketBasis m) = (Real.sqrt ((m i:ℝ)+1) : ℂ) • ketBasis (raise i m) :=
  Basis.constr_basis _ _ _ _

theorem downKet (i : σ) (m : Index σ) :
    down i (ketBasis m) = (Real.sqrt (m i) : ℂ) • ketBasis (lower i m) :=
  Basis.constr_basis _ _ _ _

theorem creation (i : σ) (v : Vec σ) :
    amplitudes (up i v) = shiftMap (create i) (amplitudes v) := by
  suffices amplitudes.comp (up i) = (shiftMap (create i)).comp amplitudes from
    DFunLike.congr_fun this v
  apply ketBasis.ext
  intro m
  rw [LinearMap.comp_apply, upKet, map_smul, coordinate, LinearMap.comp_apply, coordinate]
  exact (applyCreate i m).symm

theorem annihilation (i : σ) (v : Vec σ) :
    amplitudes (down i v) = shiftMap (annihilate i) (amplitudes v) := by
  suffices amplitudes.comp (down i) = (shiftMap (annihilate i)).comp amplitudes from
    DFunLike.congr_fun this v
  apply ketBasis.ext
  intro m
  rw [LinearMap.comp_apply, downKet, map_smul, coordinate, LinearMap.comp_apply, coordinate]
  exact (applyDestroy i m).symm

end Gravity.ClockBoson
