import YangEvenCuts.SubsetCentralDiffuse
import YangEvenCuts.SubsetTransportSelect
import YangEvenCuts.SubsetShiftExpect
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {n:ℕ}

theorem subsetCentral_select (e:Frame (2*n)) (t:Fin n→ℝ) (ht:∀ i,0≤t i) (hsum:∑ i,t i=1)
    (r:ℕ) (hr:100≤r) (hn:3*r≤n) (κ:ℝ) (hd:(r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤κ)
    (hκ:8*Real.exp 2*κ≤1/2)
    (w:Form (2*n) 2) (K u T:ℝ) (hK:1≤K) (hT:0≤T) (X:PlaneFock n)
    (hX:gradeProject (2*n) (2*r) X=X) (hNX:‖X‖≤1)
    (ζ:ℂ) (hζ:‖ζ‖=1) (ε δ:ℝ) (hε:0≤ε) (hδ:0≤δ)
    (hNorm:1-‖transportY w r K u X‖^2≤ε)
    (hClose:‖transportY w r K u X-ζ • (((‖inverseExteriorExponential ((T:ℂ) • frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i))))‖:ℂ)⁻¹) • inverseExteriorExponential ((T:ℂ) • frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))))‖^2≤δ):
    let v:=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))
    ∃ j∈subsetCentralWindow n r,0<transportBinomWeight n j ((r:ℝ)/(n:ℝ)) ∧
      ‖transportSlot w (particleR n r) ((j:ℤ)-r) (transportPhase (twoFormLower w) (particleR n r) u X)-ζ • gradeEmbed (Q v j)‖≤
        2*Real.sqrt ((4/3)*(ε+δ))+(4/3)*(ε+δ):=by
  dsimp only
  let v:=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))
  let s:=subsetCentralWindow n r
  have hP (j:ℕ) (hj:j∈s):0<normSq (twoPower v j):=by
    have hwin:|(j:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+3:=((Finset.mem_filter.mp hj).2).trans (by linarith)
    obtain ⟨h1,h2,h3,h4⟩:=subsetCentral_indices n r j hr hn hwin
    exact subsetFrame_power_positive e t ht j (subsetCentral_e_half r j (by omega) (by omega) h2.le (by omega) t ht hsum κ hd hκ).2
  exact subsetShift_selection w v r (by omega) K u T hT X hX hNX s (subsetCentralWindow_support n r (by omega) hn K hK) hP
    ζ hζ ε δ hε hδ (subsetBinom_window_mass n r (by omega) (by omega)) hNorm hClose

end YangEvenCuts
