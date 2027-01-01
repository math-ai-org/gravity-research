module
public import Gravity.ClockSchwartzFlow
public import Gravity.ClockInstrument

/-! Construct the symbol transport for the Hamiltonian chosen by the
torus device. The commutator uses that same symbol at every cutoff. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockFlow
open SpinRows SpinFourier SpinWave ClockSymbol ClockDecode
open scoped ContDiff ComplexConjugate
variable {ι κ : Type} [Fintype ι] {c : ι → ι → ι → ℝ} {H : Test ι}

theorem compactVelocity (h : HasCompactSupport H) : HasCompactSupport (velocity c H) := by
  have b : tsupport (velocity c H) ⊆ tsupport H := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra l
    apply hx
    ext i
    change (fderiv ℝ H x (direction c (fun j => x j) i)).re = 0
    rw [fderiv_of_notMem_tsupport _ l]
    rfl
  exact IsCompact.of_isClosed_subset h (isClosed_tsupport _) b

theorem regularVelocity (H : Test ι) (c : ι → ι → ι → ℝ) : ContDiff ℝ ∞ (velocity c H) := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  have d : ContDiff ℝ ∞ (fderiv ℝ H) := (H.smooth ⊤).fderiv_right (by simp)
  have l : ContDiff ℝ ∞ (fun x : Space ι => direction c (fun j => x j) i) := by
    refine (contDiff_piLp 2).mpr fun k => ?_
    change ContDiff ℝ ∞ (fun x : Space ι => ∑ j, c k i j * x j)
    have p (j : ι) : ContDiff ℝ ∞ (fun x : Space ι => x j) := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    fun_prop
  exact Complex.reCLM.contDiff.comp (d.clm_apply l)

variable [DecidableEq ι]

theorem compactJoint (p : Tests ι κ) (h : HasCompactSupport H) (i : κ)
    (u : HasCompactSupport (p.C i)) : HasCompactSupport (jointSymbol c H (p.C i) (p.G i)) := by
  have k : HasCompactSupport (principal c (p.G i) H) := by
    apply IsCompact.of_isClosed_subset h (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra l
    apply hx
    rw [principalApply _ _ (p.realG i),fderiv_of_notMem_tsupport _ l]
    rfl
  exact u.add k

theorem construct (p : Tests ι κ) (n : ℕ) (h : HasCompactSupport H)
    (u : ∀ i, HasCompactSupport (p.C i)) : Nonempty (Transport n c H p) := by
  let v := velocity (scaled n c) H
  have a : ContDiff ℝ ∞ v := regularVelocity _ _
  have k : HasCompactSupport v := compactVelocity h
  obtain ⟨X,q⟩ := existsFlow a k
  choose Y cont pull using fun i =>
    transport q a k _ (compactJoint (c := scaled n c) p h i (u i))
  refine ⟨⟨X,q.start,q.group a,fun x => ?_,fun t i => Y i t,cont,fun t i => pull i t⟩⟩
  simpa only [q.start] using q.ode 0 x

end Gravity.ClockFlow
