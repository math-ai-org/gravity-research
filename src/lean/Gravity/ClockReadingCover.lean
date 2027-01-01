module
public import Gravity.ClockReadingBracket

/-! Extend an additive identity on compactly supported tests from
neighborhoods to the full open set. No convexity of the fibers is used. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Reading
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth)

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O U V : Set Patch}
  {N M L : Patch → ℝ} {P : Patch → X} {x : Patch}

theorem supportInside (n : test U N) : tsupport N ⊆ U := by
  intro y hy
  by_contra e
  exact (notMem_tsupport_iff_eventuallyEq.mpr (n.2.2 y e)) hy

theorem splitTest (a : IsOpen U) (b : IsOpen V) (n : test (U ∪ V) N) :
    ∃ L R, test U L ∧ test V R ∧ N = L + R := by
  have k := (show IsCompact (tsupport N) from n.2.1).diff b
  have s : tsupport N \ V ⊆ U :=
    fun _ h => (supportInside n h.1).resolve_right h.2
  obtain ⟨χ,d,f,w,z⟩ := SpinSymbol.cutoff k a s
  refine ⟨χ*N,N-χ*N,⟨d.mul n.1,f.mul_right,?_⟩,
    ⟨n.1.sub (d.mul n.1),n.2.1.sub f.mul_right,?_⟩,(add_sub_cancel _ _).symm⟩
  · intro y hy
    filter_upwards [z y hy] with t ht
    simp [ht]
  intro y hy
  by_cases h : y ∈ tsupport N
  · filter_upwards [w y ⟨h,hy⟩] with t ht
    simp [ht]
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with t ht
  simp [show N t = 0 from ht]

theorem coverTests (F : (Patch → ℝ) → Prop) (z : F 0)
    (add : ∀ L R, test O L → test O R → F L → F R → F (L+R))
    (each : ∀ y ∈ O, ∃ W, IsOpen W ∧ y ∈ W ∧ W ⊆ O ∧ ∀ A, test W A → F A)
    (n : test O N) : F N := by
  have k : IsCompact (tsupport N) := n.2.1
  suffices ∃ W, IsOpen W ∧ tsupport N ⊆ W ∧ W ⊆ O ∧ ∀ A, test W A → F A by
    obtain ⟨W,_,a,_,f⟩ := this
    exact f N ⟨n.1,n.2.1,fun y hy => notMem_tsupport_iff_eventuallyEq.mp (mt (@a y) hy)⟩
  apply k.induction_on (p := fun K =>
    ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ O ∧ ∀ A, test W A → F A)
  · refine ⟨∅,isOpen_empty,Subset.rfl,empty_subset _,fun A h => ?_⟩
    have e : A = 0 := funext fun y => (h.2.2 y (notMem_empty _)).self_of_nhds
    exact e.symm ▸ z
  · rintro _ _ l ⟨W,a,e,b,f⟩
    exact ⟨W,a,l.trans e,b,f⟩
  · rintro _ _ ⟨U,a,i,u,f⟩ ⟨V,b,j,v,g⟩
    refine ⟨U ∪ V,a.union b,union_subset_union i j,union_subset u v,fun A h => ?_⟩
    obtain ⟨L,R,l,r,e⟩ := splitTest a b h
    rw [e]
    exact add L R (Chart.restrict u l) (Chart.restrict v r) (f L l) (g R r)
  intro y hy
  obtain ⟨W,a,i,u,f⟩ := each y (supportInside n hy)
  exact ⟨W,mem_nhdsWithin_of_mem_nhds (a.mem_nhds i),W,a,Subset.rfl,u,f⟩

end Gravity.ClockRecursion.Reading
