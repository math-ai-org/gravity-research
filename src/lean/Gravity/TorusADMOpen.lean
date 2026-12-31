module
public import Gravity.TorusSpatialOpen
public import Gravity.TorusSiteRead

noncomputable section
@[expose] public section
namespace Gravity.TorusADMOpen
open TorusCoordinates (Mat)
open TorusADM (space Split Shift)
open TorusTranslationForm TorusCotangent TorusRecovery TorusParseval Filter Set
open scoped Matrix.Norms.Operator Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


def square (G : Mat) := shift G ⬝ᵥ space G *ᵥ shift G - G 0 0
def lapse (G : Mat) := Real.sqrt (square G)
variable {G : Mat} {n : ℝ} {b : Shift}

theorem identify (h : Split G n b) : square G = n^2 := by
  rw [square,readShift h,h.time]
  ring

theorem reconstruct (q : (space G).PosDef) (p : 0 < square G) :
    Split G (lapse G) (shift G) := by
  refine ⟨Real.sqrt_pos.mpr p,q,?_,?_⟩
  · intro i
    rw [shift,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr q.det_pos.ne'),Matrix.one_mulVec]
  rw [lapse,Real.sq_sqrt p.le,square]
  ring

theorem near (h : Split G n b) :
    ∀ᶠ Y in 𝓝 G, (space Y).IsSymm → Split Y (lapse Y) (shift Y) := by
  have u := (smoothShift h.positive.isUnit).continuousAt
  have m : ContinuousAt square G := by
    have s := smoothSpace.continuous.continuousAt (x := G)
    have d : ContinuousAt (fun Y : Mat => Y 0 0) G := (TorusDensitized.entry 0 0).continuous.continuousAt
    let g := fun p : Shift × TorusADM.Spatial => p.1 ⬝ᵥ p.2 *ᵥ p.1
    have b : Continuous g := by simp only [g,dotProduct,Matrix.mulVec];fun_prop
    have a : ContinuousAt (fun Y => (shift Y,space Y)) G := by fun_prop
    exact (b.continuousAt.comp a).sub d
  have p : 0 < square G := by rw [identify h]; exact pow_pos h.lapse _
  filter_upwards [m.eventually (lt_mem_nhds p),
    smoothSpace.continuous.continuousAt.eventually (TorusSpatialOpen.stable h.positive)]
    with Y a c using fun e => reconstruct (c e) a

variable {I : Set ℝ} {X : TorusSpacetime.Field} {T : Slab}
  {N : ℝ → Torus → ℝ} {β : ℝ → Torus → Shift}
def time (X : TorusSpacetime.Field) (t : ℝ) (z : Torus) := lapse (spacetime X t z)
def drift (X : TorusSpacetime.Field) (t : ℝ) (z : Torus) := shift (spacetime X t z)

theorem agree {t : ℝ} (h : SplitField T.closed X N β) (m : t ∈ T.closed) :
    time X t = N t ∧ drift X t = β t := by
  refine ⟨funext fun z => ?_,funext fun z => readShift (h t m z)⟩
  rw [time,lapse,identify (h t m z),Real.sqrt_sq (h t m z).lapse.le]

theorem extend (hi : IsOpen I) (j : T.closed ⊆ I) (u : TorusSpacetime.Smooth I X)
    (h : SplitField T.closed X N β) :
    ∃ J : Set ℝ, IsOpen J ∧ T.closed ⊆ J ∧ TorusSpacetime.Smooth J X ∧
      SplitField J X (time X) (drift X) := by
  let S := {t | ∀ z, Split (spacetime X t z) (time X t z) (drift X t z)}
  refine ⟨I ∩ interior S,hi.inter isOpen_interior,fun t ht => ⟨j ht,?_⟩,
    fun t m => u t m.1,fun t m => interior_subset m.2⟩
  have c : ContinuousAt X t := by
    have e : X = fun r => TorusSpacetime.shifted X (r,0) := by
      funext r
      exact ContinuousMap.ext fun z => by
        simp [TorusSpacetime.shifted,show TorusShift.displacement 0 = 0 from rfl]
    rw [e]
    exact (u t (j ht)).continuousAt.comp (f := fun r : ℝ => (r,(0:ScalarLocalization.Patch)))
      (show ContinuousAt (fun r : ℝ => (r,(0:ScalarLocalization.Patch))) t by fun_prop)
  apply mem_interior_iff_mem_nhds.mpr
  have v := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t)
    (P := fun r z => Split (spacetime X r z) (time X r z) (drift X r z)) (fun z _ => by
      have d : ContinuousAt (fun p : ℝ × Torus => X p.1 p.2) (t,z) :=
        (c.comp continuousAt_fst).eval continuousAt_snd
      have k : ContinuousAt (fun p : ℝ × Torus => spacetime X p.1 p.2) (t,z) :=
        continuousAt_const.add (TorusJetDensity.unpack.continuous.continuousAt.comp d)
      filter_upwards [k.eventually (near (h t ht z))] with p hp
      exact hp (Matrix.ext fun _ _ => TorusTetrad.symmetry _ _ _))
  exact v.mono fun _ e z => e z (mem_univ _)

end Gravity.TorusADMOpen
