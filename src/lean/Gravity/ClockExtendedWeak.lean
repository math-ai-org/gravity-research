module
public import Gravity.ClockExtendedRegularity
public import Gravity.ClockTangentWeak

/-! Identification against arbitrary phase variations. The equation
is obtained by testing the finite matrices and taking both limits. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockExtension
open TorusModes TorusScheme TorusLegendre TorusEmbedding TorusConsistency
open TorusRealization TorusPhysical TorusLocalAtlas TorusDensityHessian
open ClockApprox (Operators Fast RegularSeed)
open ClockTangent (Stable Controlled linear coarse)
open SpatialEnergy (Op)
open Set Filter Topology LegendreFlow
open scoped ContDiff
attribute [local instance] InnerProductSpace.rclikeToReal
variable {s n m : ℕ} {C : TorusLegendre.Coefficients} {T : Slab} {B : ℝ}
  {U : ℝ → Phase} {A : TorusDensity.Atlas s C B} {hs : 3 ≤ s}
  {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
  {L : ℕ → ℝ → Op Phase} {Z : ∀ m, ℝ → Modes m} {t a : ℝ}
open TorusConcrete (model)
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusTail (smoother)
variable {X : Field} {I : Set ℝ}
open ClockTangent (Moves projectLower)
open ClockLinearODE (existsFlow)
open TorusTail (tail)
variable {v : ∀ m, ℝ → Modes m} {x : Phase} {r : ℕ}
variable {Y : ℕ → ℝ → Phase} {F : ℕ → ℝ → Phase} {g w : ℝ → Phase}
open TorusFromData (Evolution)
open TorusCauchy (Data)
variable {D : Data} {S : Slab}

theorem law (op : Operators s C T U L) (ht : t ∈ T.closed) (y w : Phase) :
    symplectic s (L s t y) w = TorusTaylor.hessian s C (U t) (smoother 1 y) w := by
  let q := TorusTaylor.hessian s C (U t)
  let z := fun m => project (s+1) m y
  have f : Tendsto (fun m => filtered s m (z m)) atTop (𝓝 (smoother 1 y)) := by
    simp only [z,← projectLower s 1]
    exact ClockLocal.projectLimit (seed s _)
  have a : Continuous (fun p : Phase × Phase => symplectic s p.1 p.2) := by fun_prop
  have b : Continuous (fun p : Phase × Phase => q p.1 p.2) := by fun_prop
  have c := (a.tendsto _).comp ((op.limit ht s y).prodMk_nhds (seed s w))
  have e := (b.tendsto _).comp (f.prodMk_nhds (ClockLocal.projectLimit (seed s w)))
  refine tendsto_nhds_unique c (e.congr' (Eventually.of_forall fun m => ?_))
  change q (filtered s m (z m)) (filtered s m (project s m w)) =
    symplectic s (embed s m (ClockApprox.matrix s m q (z m))) (embed s m (project s m w))
  rw [form]
  exact (ClockApprox.pairing _ _ _ _).symm

theorem Bundle.weak (b : Bundle s C T U L) (path : Run s C U T a x v) (y : Limit T v Y)
    (ha : a ∈ T.closed) (hx : RegularSeed x) (sub : S.closed ⊆ T.core) :
    ClockTangent.Weak s C S U (Y s) := by
  let j := 2 + loss s
  obtain ⟨K,h⟩ := isCompact_Icc.exists_bound_of_continuousOn (y.continuous (s+j))
  constructor
  · refine ⟨max K 0,le_max_right _ _,?_⟩
    intro t ht
    have l : t ∈ T.closed := Ioo_subset_Icc_self (sub ht)
    exact ⟨_,(y.lower l s j).symm,(h t l).trans (le_max_left _ _)⟩
  intro t ht
  have l : t ∈ T.closed := Ioo_subset_Icc_self (sub ht)
  refine ⟨_,b.derivative path y ha hx s (sub ht),fun w => ?_⟩
  rw [slope,law b.operators l,y.lower l]

def Smooth (I : Set ℝ) (u : ℝ → Phase) :=
  ∀ j, ∃ w : ℝ → Phase, ContDiffOn ℝ ∞ w I ∧ ∀ t ∈ I, smoother j (w t) = u t

theorem solve (b : Bundle (2*n) C T U L) (sub : S.closed ⊆ T.core)
    (ha : a ∈ S.closed) (hx : RegularSeed x) :
    ∃ u, Smooth T.core u ∧ ClockTangent.Weak (2*n) C S U u ∧ smoother (2*n) (u a) = x := by
  have p : a ∈ T.closed := Ioo_subset_Icc_self (sub ha)
  obtain ⟨v,f⟩ := b.run p x
  obtain ⟨Y,y⟩ := b.all f p hx
  refine ⟨Y (2*n),fun j => ⟨Y (2*n+j),b.time f y p hx _,fun t ht =>
    y.lower (Ioo_subset_Icc_self ht) _ _⟩,b.weak f y p hx sub,?_⟩
  have l := y.lower p 0 (2*n)
  rw [zero_add] at l
  exact l.trans (y.start f p)

theorem larger (o : IsOpen I) (sub : T.closed ⊆ I) :
    ∃ S : Slab, T.closed ⊆ S.core ∧ S.closed ⊆ I := by
  obtain ⟨ε,e,h⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (sub (left_mem_Icc.mpr T.ordered)))
  obtain ⟨δ,d,k⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (sub (right_mem_Icc.mpr T.ordered)))
  refine ⟨⟨T.lo-ε/2,T.hi+δ/2,by linarith [T.left],by linarith [T.right]⟩,?_,?_⟩
  · intro t ht
    exact ⟨lt_of_lt_of_le (by linarith) ht.1,lt_of_le_of_lt ht.2 (by linarith)⟩
  intro t ht
  change T.lo-ε/2 ≤ t ∧ t ≤ T.hi+δ/2 at ht
  by_cases a : T.lo ≤ t
  · by_cases b : t ≤ T.hi
    · exact sub ⟨a,b⟩
    exact k (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  exact h (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)

include profile in
theorem fromSolution (h : 6 ≤ 2*n) (nz : B ≠ 0) (sol : Evolution B D T X)
    (ha : a ∈ T.closed) (hx : RegularSeed x) :
    ∃ (I : Set ℝ) (u : ℝ → Phase), IsOpen I ∧ T.closed ⊆ I ∧ Smooth I u ∧
      ClockTangent.Weak (2*n) (model B h) T (lift B h X) u ∧ smoother (2*n) (u a) = x := by
  obtain ⟨I,N,β,hi,j,u,e,_⟩ := sol
  obtain ⟨J,o,k,w,f⟩ := TorusADMOpen.extend hi j ((TorusPointwise.equivalence I X).mp u) e
  obtain ⟨S,sub,d⟩ := larger o k
  obtain ⟨L,b⟩ := physical (profile := profile) h nz d w (fun _ ht z => TorusADM.chart (f _ ht z))
  obtain ⟨v,c,g,l⟩ := solve b sub ha hx
  exact ⟨S.core,v,isOpen_Ioo,sub,c,g,l⟩

end Gravity.ClockExtension
