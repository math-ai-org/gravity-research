module
public import Gravity.TorusEinsteinLimit

noncomputable section
@[expose] public section
namespace Gravity.TorusRestricted
open TorusPartial TorusCoordinateField TorusRicci TorusRegularPath TorusJetDensity
open TorusParseval (Torus)
open TorusSpacetime (Field Smooth shifted)
open TorusRecovery (spacetime SplitField)
open HarmonicJets (Index Vec)
open Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


/-! All time derivatives are taken on the measured interval itself. -/
def cylinder (T : Slab) := T.closed ×ˢ (univ : Set ScalarLocalization.Patch)

def jet (T : Slab) (Y : Field) (p : Event) : TorusLocal.Point
  | none => fderivWithin ℝ (shifted Y) (cylinder T) (origin p) (1,0) p.2
  | some none => Y p.1 p.2
  | some (some i) => fderivWithin ℝ (shifted Y) (cylinder T) (origin p)
      (0,TorusGenerator.axis i) p.2

def partialOn (T : Slab) (i : Index) (f : Event → ℝ) (p : Event) :=
  fderivWithin ℝ (f ∘ shift p) (cylinder T) (origin p) (unit i)

def curvature (T : Slab) (Y : Field) (p : Event) (i j : Index) :=
  let A := fun q => connection (jet T Y q)
  (∑ k, partialOn T k (fun q => A q i k j) p) -
    partialOn T j (fun q => (A q i).trace) p +
    (∑ k, A p i k j * (A p k).trace) - (A p i * A p j).trace

def source (T : Slab) (Y : Field) (t : ℝ) (z : Torus) :=
  TorusCurrent.current (spacetime Y t z) (TorusCurrent.gradient (jet T Y (t,z)))

def divergence (T : Slab) (Y : Field) (t : ℝ) (z : Torus) :=
  derivWithin (fun r => source T Y r z 0) T.closed t +
    ∑ i : Fin 3, deriv (fun r : ℝ => source T Y t
      (z + TorusShift.displacement (r • TorusGenerator.axis i)) i.succ) 0

def Laws (T : Slab) (κ : ℝ) (Y : Field) (t : ℝ) :=
  ∀ z : Torus, divergence T Y t z = 0 ∧
    let g := spacetime Y t z
    let v := TorusCurrent.gradient (jet T Y (t,z))
    ∀ i j, TorusEinstein.reverse g (curvature T Y (t,z)) i j =
      κ * TorusEinstein.reverse g (TorusEinstein.gradientSquare v) i j

variable {T : Slab} {X Y : Field} {I : Set ℝ} {p : Event}

theorem unique (pos : T.lo < T.hi) (t : p.1 ∈ T.closed) :
    UniqueDiffWithinAt ℝ (cylinder T) (origin p) :=
  (uniqueDiffOn_Icc pos).prod uniqueDiffOn_univ _ ⟨t,mem_univ _⟩

theorem jets (pos : T.lo < T.hi) (h : EqOn Y X T.closed)
    (u : TorusSpacetime.Smooth I X) (j : T.closed ⊆ I) (t : p.1 ∈ T.closed) :
    jet T Y p = J X p := by
  have a : EqOn (shifted Y) (shifted X) (cylinder T) := by
    intro q m
    exact ContinuousMap.ext fun z => congrArg (fun f : TorusContinuous.Fields =>
      f (z + TorusShift.displacement q.2)) (h m.1)
  have d := (fderivWithin_congr (𝕜 := ℝ) a (a (show origin p ∈ cylinder T from
    ⟨t,mem_univ _⟩))).trans (((u _ (j t)).differentiableAt (by simp)).fderivWithin (unique pos t))
  funext k
  rcases k with (_|_|i)
  · exact congrArg (fun L : SpaceTime →L[ℝ] TorusContinuous.Fields => L (1,0) p.2) d
  · exact congrArg (fun f : TorusContinuous.Fields => f p.2) (h t)
  exact congrArg (fun L : SpaceTime →L[ℝ] TorusContinuous.Fields =>
    L (0,TorusGenerator.axis i) p.2) d

theorem partialEq (pos : T.lo < T.hi) (t : p.1 ∈ T.closed) (i : Index)
    {f g : Event → ℝ} (e : ∀ q : Event, q.1 ∈ T.closed → f q = g q)
    (s : TorusPartial.smooth g p) : partialOn T i f p = diff i g p := by
  have a : EqOn (f ∘ shift p) (g ∘ shift p) (cylinder T) := fun q m => e _ m.1
  rw [partialOn,fderivWithin_congr a (a ⟨t,mem_univ _⟩),
    (s.differentiableAt (by simp)).fderivWithin (unique pos t)]
  rfl


theorem ricciEq (pos : T.lo < T.hi) (h : EqOn Y X T.closed)
    (u : TorusBianchi.Region I X) (j : T.closed ⊆ I) (t : p.1 ∈ T.closed) :
    curvature T Y p = ricci X p := by
  have m := jetSmooth u.hi u.h (p := p) (j t)
  have d := u.chart p (j t)
  have e (q : Event) (b : q.1 ∈ T.closed) :
      connection (jet T Y q) = Γ X q := congrArg TorusJetDensity.connection (jets pos h u.h j b)
  funext i l
  simp only [curvature,ricci]
  have a (k : Index) : partialOn T k (fun q => connection (jet T Y q) i k l) p =
      diff k (christoffel X k i l) p := by
    exact partialEq pos t k (fun q b => by rw [e q b];rfl) (smoothConnection m d _ _ _)
  have b : partialOn T l (fun q => (connection (jet T Y q) i).trace) p =
      diff l (trace X i) p :=
    partialEq pos t l (fun q b => by rw [e q b];rfl) (smoothTrace m d _)
  simp only [a,b,e p t,christoffel,trace]

open TorusFirstVariation (base atZero dt formSmooth)
variable {N β} {t : ℝ}
theorem temporal (hi : IsOpen I) (u : TorusSpacetime.Smooth I X)
    (a : SplitField I X N β) (m : t ∈ I) (z : Torus) :
    DifferentiableAt ℝ (fun r => TorusCurrent.fluxField X r z 0) t := by
  have d : TorusEuler.regular I X := fun r b y => TorusADM.chart (a r b y)
  let v := TorusBlocks.put (TorusCurrent.slot 0) (TorusDisplacement.scalar 1)
  have f := dt 1 (formSmooth 1 hi u d m)
  let E : TorusFirstVariation.Family →L[ℝ] TorusFirstVariation.Covector :=
    ContinuousMap.evalCLM ℝ z
  have d₀ : DifferentiableAt ℝ (TorusFirstVariation.base 1 X) t := f.differentiableAt
  have c : DifferentiableAt ℝ (fun r => (TorusFirstVariation.base 1 X r z) v) t := by
    change DifferentiableAt ℝ (fun r => E (TorusFirstVariation.base 1 X r) v) t
    have a := E.differentiableAt.comp t d₀
    exact a.clm_apply (differentiableAt_const v)
  apply c.neg.congr_of_eventuallyEq
  filter_upwards [hi.mem_nhds m] with r b
  rw [Pi.neg_apply,atZero 1 d b]
  simp only [v,TorusCurrent.value 1 a b,neg_neg]

theorem divergenceEq (pos : T.lo < T.hi) (h : EqOn Y X T.closed)
    (hi : IsOpen I) (u : TorusSpacetime.Smooth I X) (j : T.closed ⊆ I)
    (a : SplitField I X N β) (m : t ∈ T.closed) (z : Torus) :
    divergence T Y t z = TorusCurrent.divergence (TorusCurrent.fluxField X) t z := by
  have c (r) (b : r ∈ T.closed) (w : Torus) :
      source T Y r w = TorusCurrent.fluxField X r w := by
    rw [source,jets pos h u j (p := (r,w)) b,spacetime,h b]
    rfl
  have e : EqOn (fun r => source T Y r z 0)
      (fun r => TorusCurrent.fluxField X r z 0) T.closed :=
    fun r b => congrFun (c r b z) 0
  rw [divergence,derivWithin_congr e (e m),
    (temporal hi u a (j m) z).derivWithin (uniqueDiffOn_Icc pos t m)]
  simp only [c t m,TorusCurrent.divergence]

theorem laws (pos : T.lo < T.hi) (h : EqOn Y X T.closed)
    (hi : IsOpen I) (u : TorusSpacetime.Smooth I X) (j : T.closed ⊆ I)
    (a : SplitField I X N β) (m : t ∈ T.closed) {κ : ℝ}
    (e : TorusEinsteinLimit.Laws κ X t) : Laws T κ Y t := by
  intro z
  refine ⟨(divergenceEq pos h hi u j a m z).trans (e.1 z),?_⟩
  rw [ricciEq pos h (TorusBianchi.region hi u a) j (p := (t,z)) m,
    jets pos h u j (p := (t,z)) m,spacetime,h m]
  exact e.2 z

end Gravity.TorusRestricted
