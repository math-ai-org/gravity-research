module
public import Gravity.GraphInterference

/-! Fix the apparatus on a compact set before evaluating a trajectory.
The off-diagonal decoder is independent of heat time and normalization. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphProtocol
open GraphLog GraphState GraphHeat GraphCoordinates GraphRank GraphInterference
open Set Filter
open scoped Matrix.Norms.Operator
open scoped ContDiff Topology Matrix

abbrev Pair (κ : Type) := (κ → ℝ) × (κ → ℝ)
structure Net (ι κ : Type) where
  weight : (κ → ℝ) → Mat ι
  unpack : Mat ι → (κ → ℝ)

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

def Correct (N : Net ι κ) (q : κ → ℝ) : Prop :=
  ContDiffAt ℝ ∞ N.weight q ∧ (N.weight q).IsSymm ∧
  (∀ i j, i ≠ j → 0 < N.weight q i j) ∧
  ∀ A : Mat ι, (∀ i j, i ≠ j → A i j = N.weight q i j) →
    N.unpack A = q ∧ DifferentiableAt ℝ N.unpack A

structure Setting (ι : Type) where
  ref : ι
  heatTime : ℝ
  scale : ℝ

variable (N : Net ι κ) (s : Setting ι)

def source (q : κ → ℝ) := heat s.heatTime (N.weight q)
def decode (C : Mat ι) := N.unpack (-reading s.heatTime C)
def probabilities := chart s.ref (source N s)
def θ (z : Pair κ) := phase s.scale (probabilities N s) z.1 z.2
def target (z : Pair κ) (i : Slot ι) := state (source N s z.1) (θ N s z) i.1 i.2
def output (z : Pair κ) : Output ι := density (source N s z.1) (θ N s z)
def readout := inspect s.ref (source N s) s.scale (decode N s)

def Local (q : κ → ℝ) :=
  Correct N q ∧ Window (gen s.heatTime (N.weight q))

def Ready (z : Pair κ) :=
  0 < s.heatTime ∧ 0 < s.scale ∧ (∀ᶠ q in 𝓝 z.1, Local N s q) ∧
    ∀ l, |θ N s z l| < Real.pi

variable {N s} {q : κ → ℝ} {z : Pair κ}

omit [DecidableEq κ] in
theorem direct (p : 0 < s.heatTime) (a : Local N s q) :
    Valid (source N s q) ∧ ContDiffAt ℝ ∞ (source N s) q ∧
    decode N s (source N s q) = q ∧ DifferentiableAt ℝ (decode N s) (source N s q) := by
  have v := valid p a.2 a.1.2.1 a.1.2.2.1
  have e := a.1.2.2.2 (-reading s.heatTime (source N s q)) (fun i j d => by
    rw [Matrix.neg_apply,source,recovered p a.2 i j d,neg_neg])
  have m : DifferentiableAt ℝ (fun C : Mat ι => -reading s.heatTime C) (source N s q) :=
    ((contDiffAt_const (c := -s.heatTime⁻¹)).smul a.2.2.2.1).neg.differentiableAt one_ne_zero
  exact ⟨v,(GraphHeat.smooth a.2).comp q a.1.1,e.1,e.2.comp (source N s q) (f := fun C => -reading s.heatTime C) m⟩

theorem immersion (p : 0 < s.heatTime) (a : ∀ᶠ y in 𝓝 q, Local N s y) :
    ContDiffAt ℝ ∞ (probabilities N s) q ∧ IsUnit (gram (probabilities N s) q) := by
  obtain ⟨v,d,_,h⟩ := direct p a.self_of_nhds
  have m : ContDiffAt ℝ ∞ (probabilities N s) q :=
    (encode s.ref _).comp q d
  let f := probabilities N s
  let g := decode N s ∘ reduced s.ref
  have l : reduced s.ref (f q) = source N s q := GraphCoordinates.left s.ref v
  have k : DifferentiableAt ℝ g (f q) := by
    apply DifferentiableAt.comp (f q) _ ((GraphCoordinates.decode s.ref (f q)).differentiableAt
      (by simp))
    rw [l]
    exact h
  refine ⟨m,rank (m.differentiableAt (by simp)) k ?_⟩
  filter_upwards [a] with y hy
  obtain ⟨vy,_,eq,_⟩ := direct p hy
  exact (congrArg (decode N s) (GraphCoordinates.left s.ref vy)).trans eq

theorem calibrate (N : Net ι κ) (r : ι) {K : Set (Pair κ)}
    (k : IsCompact K) (h : ∀ z ∈ K, ∀ᶠ y in 𝓝 z.1, Correct N y) :
    ∃ s : Setting ι, ∀ z ∈ K, Ready N s z := by
  let : Nonempty ι := ⟨r⟩
  have a : ContinuousOn (fun z : Pair κ => N.weight z.1) K := fun z hz =>
    ((h z hz).self_of_nhds.1.continuousAt.comp (f := Prod.fst) continuousAt_fst).continuousWithinAt
  obtain ⟨ε,p,U,o,u,v⟩ := common (k.image_of_continuousOn a)
  have b (z : Pair κ) (hz : z ∈ K) :
      ∀ᶠ q in 𝓝 z.1, Local N ⟨r,ε,1⟩ q := by
    have t := h z hz
    have j := t.self_of_nhds.1.continuousAt (o.mem_nhds (u (mem_image_of_mem _ hz)))
    filter_upwards [t,j] with q hq hq' using ⟨hq,v _ hq'⟩
  obtain ⟨c,hc,w⟩ := scale k (f := probabilities N ⟨r,ε,1⟩)
    (fun z hz => immersion p (b z hz))
  exact ⟨⟨r,ε,c⟩,fun z hz => ⟨p,hc,b z hz,w z hz⟩⟩

theorem read (a : Ready N s z) : readout N s (output N s z) = z := by
  obtain ⟨v,_,d,_⟩ := direct a.1 a.2.2.1.self_of_nhds
  obtain ⟨f,h⟩ := immersion a.1 a.2.2.1
  exact data s.ref v d a.2.1 (f.differentiableAt (by simp)) h z.2 a.2.2.2

theorem canonicalPair (a : Ready N s z) (v : κ → ℝ) :
    ((-s.scale) • θ N s z) ⬝ᵥ fderiv ℝ (probabilities N s) z.1 v = z.2 ⬝ᵥ v :=
  canonical a.2.1 (immersion a.1 a.2.2.1).2 _ _

theorem smooth (a : Ready N s z) (i : Slot ι) :
    ContDiffAt ℝ ∞ (fun x => target N s x i) z := by
  obtain ⟨v,d,_,_⟩ := direct a.1 a.2.2.1.self_of_nhds
  obtain ⟨f,h⟩ := immersion a.1 a.2.2.1
  exact (stateSmooth v (θ N s z) i.1 i.2).comp z
    (f := fun x : Pair κ => (source N s x.1,θ N s x))
    ((d.comp z (f := Prod.fst) contDiffAt_fst).prodMk (phaseSmooth f h s.scale z.2))

theorem norm (a : Ready N s z) :
    (∑ i, target N s z i * star (target N s z i)) = 1 := by
  rw [Fintype.sum_prod_type]
  exact normalizedState (direct a.1 a.2.2.1.self_of_nhds).1 (θ N s z)

theorem commutator (a : Ready N s z) (F G : ι → ℝ) (i : ι) :
    response s.heatTime (trace (output N s z)) F G i =
      1/2 * ∑ j, N.weight z.1 i j * (F j-F i) * (G j-G i) := by
  rw [output,partialTrace (direct a.1 a.2.2.1.self_of_nhds).1]
  exact row a.1 a.2.2.1.self_of_nhds.2 F G i

end Gravity.GraphProtocol
