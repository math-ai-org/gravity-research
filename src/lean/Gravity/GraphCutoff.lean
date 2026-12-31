module
public import Gravity.GraphPacking
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A single smooth rotation symbol agrees with the graph throughout
a neighbourhood of a prescribed compact measurement range. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphCutoff
open GraphProtocol GraphPacking Set Filter Metric
open scoped Matrix.Norms.Operator
open scoped Topology ContDiff

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {K U : Set E}

def Cut (K U : Set E) :=
  ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ (∀ x ∈ K, ∀ᶠ y in 𝓝 x, b y = 1) ∧
    ∀ x ∉ U, ∀ᶠ y in 𝓝 x, b y = 0

theorem cutoff (k : IsCompact K) (o : IsOpen U) (h : K ⊆ U) : Cut K U := by
  apply k.induction_on (p := fun s => Cut s U)
  · exact ⟨0,contDiff_const,fun _ e => e.elim,fun _ _ => Eventually.of_forall fun _ => rfl⟩
  · rintro A B d ⟨f,hf,f1,f0⟩
    exact ⟨f,hf,fun x hx => f1 x (d hx),f0⟩
  · rintro A B ⟨f,hf,f1,f0⟩ ⟨g,hg,g1,g0⟩
    refine ⟨f+g-f*g,(hf.add hg).sub (hf.mul hg),?_,?_⟩
    · rintro x (a|a)
      · filter_upwards [f1 x a] with y hy; simp [hy]
      · filter_upwards [g1 x a] with y hy; simp [hy]
    · intro x hx
      filter_upwards [f0 x hx,g0 x hx] with y a b; simp [a,b]
  intro x hx
  obtain ⟨r,p,u⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (h hx))
  let b : ContDiffBump x := ⟨r/2,r,half_pos p,half_lt_self p⟩
  refine ⟨ball x b.rIn,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ b.rIn_pos),
    b,b.contDiff,fun _ hy => b.eventuallyEq_one_of_mem_ball hy,fun y hy => ?_⟩
  exact notMem_tsupport_iff_eventuallyEq.mp (by rw [b.tsupport_eq]; exact fun z => hy (u z))

theorem extend (k : IsCompact K) {f : E → H}
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g : E → H, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  let U := interior {x | ContDiffAt ℝ ∞ f x}
  obtain ⟨b,s,a,z⟩ := cutoff k (show IsOpen U from isOpen_interior)
    (fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx))
  refine ⟨fun x => b x • f x,contDiff_iff_contDiffAt.mpr fun x => ?_,?_⟩
  · by_cases p : x ∈ U
    · exact s.contDiffAt.smul (interior_subset p)
    apply (contDiffAt_const (c := (0:H))).congr_of_eventuallyEq
    filter_upwards [z x p] with y hy; simp [hy]
  intro x hx
  filter_upwards [a x hx] with y hy; simp [hy]

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {N : Net ι κ} {s : Setting ι}

theorem nearby {z : Pair κ} (h : Ready N s z) : ∀ᶠ y in 𝓝 z, Ready N s y := by
  have a := h.2.2.1
  have l : ∀ᶠ y in 𝓝 z, ∀ᶠ q in 𝓝 y.1, Local N s q :=
    continuousAt_fst.eventually a.eventually_nhds
  obtain ⟨f,u⟩ := immersion h.1 a
  have c : ContinuousAt (θ N s) z := (GraphRank.phaseSmooth f u s.scale z.2).continuousAt
  have b : ∀ᶠ y in 𝓝 z, ∀ i, |θ N s y i| < Real.pi :=
    eventually_all.mpr fun i => ((continuousAt_pi.mp c i).abs) (gt_mem_nhds (h.2.2.2 i))
  filter_upwards [l,b] with y m n using ⟨h.1,h.2.1,m,n⟩

def Works (N : Net ι κ) (s : Setting ι) (R : E → Pair κ) (x : E) :=
  Ready N s (R x) ∧ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ R y

theorem rotation {R : E → Pair κ} (k : IsCompact K) (a : ∀ x ∈ K, Works N s R x) :
    ∃ ψ : E → SpinRows.Row (Register ι), ContDiff ℝ ∞ ψ ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Ready N s (R y) ∧ ψ y = pad (target N s (R y)) := by
  have p (x : E) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, Ready N s (R y) :=
    (a x hx).2.self_of_nhds.continuousAt.eventually (nearby (a x hx).1)
  obtain ⟨ψ,d,l⟩ := extend k (f := fun y => pad (target N s (R y))) fun x hx =>
    ((p x hx).and (a x hx).2).mono fun y u => (GraphPacking.smooth u.1).comp y u.2
  exact ⟨ψ,d,fun x hx => (p x hx).and (l x hx)⟩

end Gravity.GraphCutoff
