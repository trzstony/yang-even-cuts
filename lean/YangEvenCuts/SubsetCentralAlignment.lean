import YangEvenCuts.SubsetCentralExpect
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {n:ℕ}

theorem subsetCentral_alignment (e:Frame (2*n)) (t:Fin n→ℝ) (ht:∀ i,0≤t i) (hsum:∑ i,t i=1)
    (r j:ℕ) (hr:100≤r) (hn:3*r≤n) (hj:j∈subsetCentralWindow n r) (κ:ℝ)
    (hκ:0≤κ) (hκ1:κ≤1) (hκ2:8*Real.exp 2*κ≤1/2)
    (hd:(r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤κ)
    (w:Form (2*n) 2) (hw:IsUnit w) (X:PlaneFock n)
    (hX:gradeProject (2*n) (2*r) X=X) (hNX:‖X‖≤1)
    (u eps:ℝ) (heps:0≤eps) (hcentral:pairCentralProj (twoFormLower w) (particleR n r) eps X=X)
    (ζ:ℂ) (hζ:‖ζ‖=1) (D:ℝ) (hD:0≤D)
    (hclose:‖transportSlot w (particleR n r) ((j:ℤ)-r) (transportPhase (twoFormLower w) (particleR n r) u X)-
      ζ • gradeEmbed (Q (frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))) j)‖≤D):
    let v:=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))
    let R:=particleR n r
    normSq (w-inner v w • v)≤2*(eps+5/Real.sqrt (r:ℝ)+10*D+subsetCentralRate r κ+
      (Real.sqrt (24*κ/(r:ℝ))+subsetPerpConstant)/Real.sqrt R):=by
  dsimp only
  let v:=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))
  let R:=particleR n r
  let q:=fun k=>gradeEmbed (Q v k)
  have hwin:|(j:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ):=(Finset.mem_filter.mp hj).2
  obtain ⟨hj1,hjn,hj2,hj3⟩:=subsetCentral_indices n r j hr hn (hwin.trans (by linarith))
  let k:=j-1
  have hk:k+1=j:=by unfold k; omega
  have hkr:|(k:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+3:=by
    have hk':(k:ℝ)=(j:ℝ)-1:=by unfold k; rw [Nat.cast_sub hj1,Nat.cast_one]
    rw [hk',show (j:ℝ)-1-(r:ℝ)=((j:ℝ)-(r:ℝ))+(-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_one]; linarith
  let d:=((k+1:ℕ):ℝ)*Real.sqrt (subsetElem Finset.univ t (k+1)/subsetElem Finset.univ t k)
  obtain ⟨hv,hqk,hqk',hcreation,hcontract,hscale,hperp⟩:=subsetCentral_pair_bounds e t ht hsum r k hr hn hkr κ hκ hκ1 hκ2 hd
  change ‖q (k+1)‖=1 at hqk'
  rw [hk] at hqk'
  change ‖twoFormLower v (q (k+1))-(d:ℂ) • q k‖^2≤_ at hcontract
  rw [hk] at hcontract
  have hC:‖twoFormLower v (q j)-(d:ℂ) • q k‖≤Real.sqrt (24*κ/(r:ℝ)):=by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact hcontract
  have hperp':∀ z:Form (2*n) 2,IsUnit z→inner z v=0→‖twoFormLower z (q j)‖≤subsetPerpConstant:=by
    intro z hz h
    have H:=hperp z hz h
    change ‖twoFormLower z (q (k+1))‖≤_ at H
    rwa [hk] at H
  have hsc:=subsetCentral_rate_bound n r k hr hn hkr κ hκ d hscale
  have hsc':d/Real.sqrt R≤1+subsetCentralRate r κ:=by rw [abs_le] at hsc; linarith [hsc.2]
  have H:=subsetCentral_expect w hw r j hr hn (hwin.trans (by linarith)) X (q j) hX hNX u eps heps hcentral
    (gradeProject_fix (Q v j)) hqk' ζ hζ D hD hclose
  have hR:0<R:=(transport_particleR_min (by omega:0<r) (by omega:r<n)).1
  exact subset_split_alignment w v hw hv (q j) (q k) hqk R d (Real.sqrt (24*κ/(r:ℝ))) subsetPerpConstant
    (subsetCentralRate r κ) (eps+5/Real.sqrt (r:ℝ)+10*D) hR (by positivity) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by unfold subsetCentralRate; positivity) (by positivity) hsc' hC hperp' H

end YangEvenCuts
