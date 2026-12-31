module
public import Gravity.TorusRules

/-! Coordinate Ricci tensor of the measured metric. Its symmetry
uses the logarithmic derivative of the metric volume. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusRicci
open TorusPartial TorusSpacetime TorusCoordinateField TorusJetDensity
open TorusDensitized (entry vol)
open TorusRules Filter
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

def christoffel (X : Field) (k i j : Index) (p : Event) := Γ X p i k j
def trace (X : Field) (i : Index) (p : Event) := (Γ X p i).trace
def clock (X : Field) (i : Index) (p : Event) := C X p i
def logVolume (X : Field) (p : Event) := Real.log (vol (G X p))

def ricci (X : Field) (p : Event) (i j : Index) :=
  (∑ k, diff k (christoffel X k i j) p) - diff j (trace X i) p +
    (∑ k, christoffel X k i j p * trace X k p) - (Γ X p i * Γ X p j).trace

theorem torsion (X : Field) (k i j : Index) : christoffel X k i j = christoffel X k j i :=
  funext fun p => TorusConnection.torsion _ (sym (J X p)) i k j

variable {X : Field} {I : Set ℝ} {p : Event}

theorem smoothConnection (u : smooth (J X) p) (d : good (J X p)) (k i j : Index) :
    smooth (christoffel X k i j) p :=
  (u.comp (contDiffAt_pi.mp (TorusJetSmooth.christoffel d) i)).clm (entry k j)

theorem smoothClock (u : smooth (J X) p) (d : good (J X p)) (i : Index) :
    smooth (clock X i) p :=
  u.comp (contDiffAt_pi.mp (TorusJetSmooth.vector d) i)

theorem smoothTrace (u : smooth (J X) p) (d : good (J X p)) (i : Index) :
    smooth (trace X i) p :=
  sum fun k => smoothConnection u d k i k

theorem volume (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p)) :
    smooth (fun q => vol (G X q)) p :=
  (metricSmooth h t).comp (TorusDensitized.smoothDet.contDiffAt.neg.sqrt
    (neg_ne_zero.mpr (regular d).ne))

theorem derivative (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p)) (i : Index) :
    diff i (fun q => vol (G X q)) p = vol (G X p) * trace X i p := by
  have a : (G X p).det < 0 := regular d
  have b : DifferentiableAt ℝ vol (G X p) :=
    (TorusDensitized.smoothDet.contDiffAt.neg.sqrt (neg_ne_zero.mpr a.ne)).differentiableAt
      (by simp)
  rw [chain (metricSmooth h t) b,metricDiff h t]
  refine (TorusDensitized.volumeDerivative a _).trans (congrArg (vol (G X p) * ·) ?_)
  exact TorusConnection.trace (TorusDensitized.unit a) (TorusTetrad.symmetry _) (sym (J X p)) i

theorem logDerivative (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p)) (i : Index) :
    diff i (logVolume X) p = trace X i p := by
  have a : vol (G X p) ≠ 0 := (TorusDensitized.positive (regular d)).ne'
  have s : smooth (logVolume X) p :=
    (volume h t d).comp (contDiffAt_id.log (by exact a))
  have r := along (volume h t d) i
  rw [derivative h t d] at r
  have b := (r.log (by rw [initial]; exact a)).deriv
  rw [initial,mul_comm,mul_div_cancel_right₀ _ a] at b
  exact (diffAlong s i).trans b

theorem traceSym (hi : IsOpen I) (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p))
    (i j : Index) : diff j (trace X i) p = diff i (trace X j) p := by
  have a : vol (G X p) ≠ 0 := (TorusDensitized.positive (regular d)).ne'
  have s : smooth (logVolume X) p :=
    (volume h t d).comp (contDiffAt_id.log (by exact a))
  have e (k : Index) : trace X k =ᶠ[𝓝 p] diff k (logVolume X) := by
    have l : ContinuousAt (J X) p := by
      have z := (TorusFirstVariation.smoothJet hi h _ t).continuousAt
      have c : ContinuousAt (TorusFirstVariation.jets X) p.1 := by
        have e : TorusFirstVariation.jets X =
            fun r => TorusFamilies.shifted (TorusFirstVariation.jets X) (r,0) :=
          funext fun r => (TorusFamilies.zero _ r).symm
        rw [e]
        exact z.comp (f := fun r => (r,0)) (by fun_prop)
      exact (c.comp continuousAt_fst).eval continuousAt_snd
    filter_upwards [l.eventually (openGood d),continuousAt_fst (hi.mem_nhds t)] with q hq tq
    exact (logDerivative h tq hq k).symm
  rw [TorusRules.congr (e i),TorusRules.congr (e j),commute s]

theorem symmetric (hi : IsOpen I) (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p))
    (i j : Index) : ricci X p i j = ricci X p j i := by
  simp only [ricci,traceSym hi h t d i j,torsion X _ i j,Matrix.trace_mul_comm (Γ X p i)]

end Gravity.TorusRicci
