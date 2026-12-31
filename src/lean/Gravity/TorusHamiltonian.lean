module
public import Gravity.TorusDisplacement
public import Gravity.TorusDynamical

/-! Spatially integrated, off-shell energy on the same continuous
representatives used by the decoder. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusHamiltonian
open TorusModes TorusFrame TorusParseval TorusGradient TorusChain TorusContinuous
open TorusCoefficients TorusDisplacement TorusADM TorusScalarEnergy MeasureTheory
open TorusConcrete (region model)
open scoped Topology

variable {s : ℕ} (hs : 3 ≤ s) {x : Phase}

def metric (hs : 3 ≤ s) (x : Phase) (z : Torus) := TorusLocal.metric (position hs x.fst z)
def derivs (hs : 3 ≤ s) (x : Phase) (z : Torus) (i : Fin 3) :=
  realize hs (gradient i x.fst) z
def mom (hs : 3 ≤ s) (x : Phase) (z : Torus) := realize hs x.snd z

def density (B : ℝ) (hs : 3 ≤ s) (x : Phase) (z : Torus) :=
  localEnergy B (metric hs x z) (derivs hs x z) (mom hs x z)

def ADM (hs : 3 ≤ s) (x : Phase) (N : Torus → ℝ) (β : Torus → Shift) :=
  ∀ z, Split (metric hs x z) (N z) (β z)

theorem regular {N : Torus → ℝ} {β : Torus → Shift} (a : ADM hs x N β) :
    x.fst ∈ region hs := fun z => TorusADM.chart (a z)

variable {B : ℝ} (h : 6 ≤ s)

theorem integrated (nz : B ≠ 0) (r : x.fst ∈ region (order h)) :
    Integrable (density B (order h) x) volume48 ∧
    LegendreFlow.energy (TorusLegendre.system s (model B h)) x =
      ∫ z, density B (order h) x z ∂volume48 := by
  let A := TorusConcrete.atlas h nz
  let F := A.frame x.fst
  let u := TorusLegendre.velocity (model B h) x
  let k := fun z => TorusDensity.work s F x.snd u z - TorusDensity.localAction s F B u z
  have hk : Integrable k volume48 :=
    (TorusDensity.parseval s F x.snd u).1.sub (TorusDensity.integral (A.read _ r) u).1
  have e : k =ᵐ[volume48] density B (order h) x := by
    filter_upwards [TorusDensity.momentumRead A (x := x) nz r,
      represents (order h) x.snd,ae_all_iff.mpr (fun i =>
        represents (order h) (gradient i x.fst))] with z v p g
    have a : F.spatial z = derivatives (TorusTetrad.localFrame (position (order h) x.fst z))
        (derivs (order h) x z) := by
      have b (i) : derivs (order h) x z i = read s (gradient i x.fst) z := g i
      simp only [derivatives,b]
      rfl
    change tangent F.basis s u z = HarmonicSymbol.velocity B (F.volume z) (F.time z)
      (TorusDensity.mixed F B z) (cotangent F.basis s x.snd z) at v
    have q : mom (order h) x z = read s x.snd z := p
    simp only [k,TorusDensity.work,TorusDensity.localAction,v,TorusDensity.mixed,a,
      density,localEnergy,TorusMatter.energy,q]
    rfl
  exact ⟨hk.congr e,(TorusDensity.hamiltonian (x := x) (A.read _ r)).trans (integral_congr_ae e)⟩


structure Pure (hs : 3 ≤ s) (v : Phase) (f p : Torus → ℝ) (k : Torus → Shift) : Prop where
  position : ∀ z, TorusChain.position hs v.fst z = scalar (f z)
  momentum : ∀ z, mom hs v z = scalar (p z)
  space : ∀ z i, derivs hs v z i = scalar (k z i)

variable {f p : Torus → ℝ} {k β : Torus → Shift} {N : Torus → ℝ} {v : Phase}

theorem smulScalar (r b : ℝ) : r • scalar b = scalar (r*b) := by
  funext i
  simp [scalar,Pi.single_apply,mul_ite]

theorem fixedMetric (d : Pure hs v f p k) (x : Phase) (r : ℝ) (z : Torus) :
    metric hs (x + r • v) z = metric hs x z := by
  change TorusLocal.metric (position hs (x.fst + r • v.fst) z) = _
  rw [map_add,map_smul,add_apply,smul_apply,d.position,smulScalar,TorusDisplacement.metric]
  rfl

theorem same (d : Pure hs v f p k) (a : ADM hs x N β) (r : ℝ) : ADM hs (x + r • v) N β := by
  intro z
  rw [fixedMetric hs d]
  exact a z

theorem moved (B : ℝ) (d : Pure hs v f p k) (x : Phase) (r : ℝ) (z : Torus) :
    density B hs (x + r • v) z = localEnergy B (metric hs x z)
      (displaced (derivs hs x z) (k z) r) (mom hs x z + scalar (r * p z)) := by
  have b : mom hs (x + r • v) z = mom hs x z + scalar (r * p z) := by
    change realize hs (x.snd + r • v.snd) z = _
    rw [map_add,map_smul,add_apply,smul_apply,← smulScalar,← d.momentum]
    rfl
  have e : derivs hs (x + r • v) z = displaced (derivs hs x z) (k z) r := by
    funext i
    change realize hs (gradient i (x.fst + r • v.fst)) z = derivs hs x z i + scalar (r * k z i)
    rw [map_add,map_smul,map_add,map_smul,add_apply,smul_apply,← smulScalar,← d.space]
    rfl
  rw [density,e,b,fixedMetric hs d]

def reading (c : Torus → Coeff) (p : Torus → ℝ) (k : Torus → Shift) :=
  ∫ z, response (c z) (p z) (k z) ∂volume48

def coefficients (hs : 3 ≤ s) (x : Phase) (N : Torus → ℝ) (β : Torus → Shift) (z : Torus) :=
  fromADM (metric hs x z) (N z) (β z)

theorem energyDifference (nz : B ≠ 0) (a : ADM (order h) x N β) (d : Pure (order h) v f p k)
    {r : ℝ} (hr : r ≠ 0) :
    PulseLimit.difference (LegendreFlow.energy (TorusLegendre.system s (model B h))) x v r =
      reading (coefficients (order h) x N β) p k := by
  have e := integrated h nz (regular _ a)
  have plus := integrated h nz (regular _ (same _ d a r))
  have minus := integrated h nz (regular _ (same _ d a (-r)))
  have sum : Integrable (fun z => density B (order h) (x + r • v) z +
      density B (order h) (x + (-r) • v) z) volume48 := plus.1.add minus.1
  rw [PulseLimit.difference,plus.2,minus.2,e.2,← integral_add plus.1 minus.1,
    ← integral_const_mul,← integral_sub sum (e.1.const_mul 2),
    ← integral_div,reading]
  apply integral_congr_ae
  filter_upwards with z
  rw [moved _ B d,moved _ B d,density,TorusDisplacement.central B (a z)
    (TorusTetrad.symmetry _),mul_div_cancel_left₀ _ (pow_ne_zero 2 hr)]
  rfl
end Gravity.TorusHamiltonian
