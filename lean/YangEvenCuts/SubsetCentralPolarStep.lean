import YangEvenCuts.SubsetCentralAlignment
import YangEvenCuts.SubsetGradePolar
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {n:ℕ}
attribute [local irreducible] twoFormLower transportP transportB transportPolar gradeEmbed gradeProject

theorem subsetCentral_polar_step (e:Frame (2*n)) (t:Fin n→ℝ) (ht:∀ i,0≤t i) (hsum:∑ i,t i=1)
    (r j:ℕ) (hr:100≤r) (hn:3*r≤n) (hj:|(j:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+2) (κ:ℝ)
    (hκ:0≤κ) (hκ1:κ≤1) (hκ2:8*Real.exp 2*κ≤1/2)
    (hd:(r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤κ) (hRate:subsetCentralRate r κ≤1/2)
    (w:Form (2*n) 2) (hw:IsUnit w) (μ:ℝ) (hμ:0≤μ) (hμ1:μ≤3/4)
    (hAlign:normSq (w-inner (frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))) w •
      frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i))))≤μ):
    let v:=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))
    let q:=fun k=>gradeEmbed (Q v k)
    let a:=inner v w
    let d:=((j+1:ℕ):ℝ)*Real.sqrt (subsetElem Finset.univ t (j+1)/subsetElem Finset.univ t j)
    let R:=particleR n r
    let b:=a*((d/Real.sqrt R:ℝ):ℂ)
    let E:ℝ:=(Real.sqrt (24*κ/(r:ℝ))+Real.sqrt (subsetPerpConstant^2+1)*Real.sqrt μ)/Real.sqrt R
    let P:=transportP w R
    ‖transportPolar P (q j)-(a/(‖a‖:ℂ)) • q (j+1)‖≤68*E ∧
      ‖star (transportPolar P) (q (j+1))-(star a/(‖a‖:ℂ)) • q j‖≤68*E ∧
      ‖transportB w R (q (j+1))-((‖b‖^2:ℝ):ℂ) • q (j+1)‖≤4*E:=by
  dsimp only
  let v:=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))
  let q:=fun k=>gradeEmbed (Q v k)
  let a:=inner v w
  let d:=((j+1:ℕ):ℝ)*Real.sqrt (subsetElem Finset.univ t (j+1)/subsetElem Finset.univ t j)
  let R:=particleR n r
  let b:=a*((d/Real.sqrt R:ℝ):ℂ)
  let B:=Real.sqrt (24*κ/(r:ℝ))
  let C:=subsetPerpConstant
  let E:ℝ:=(B+Real.sqrt (C^2+1)*Real.sqrt μ)/Real.sqrt R
  let P:=transportP w R
  let z:=w-a • v
  have hwin:|(j:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+3:=hj.trans (by linarith)
  obtain ⟨hj1,hjn,hj2,hj3⟩:=subsetCentral_indices n r j hr hn hwin
  obtain ⟨hv,hq,hq',hcreate,hlower,hscale,hperpy⟩:=subsetCentral_pair_bounds e t ht hsum r j hr hn hwin κ hκ hκ1 hκ2 hd
  let k:=j-1
  have hk:k+1=j:=by unfold k; omega
  have hkr:|(k:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+3:=by
    have hk':(k:ℝ)=(j:ℝ)-1:=by unfold k; rw [Nat.cast_sub hj1,Nat.cast_one]
    rw [hk',show (j:ℝ)-1-(r:ℝ)=((j:ℝ)-(r:ℝ))+(-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_one]; linarith
  obtain ⟨_,_,_,_,_,_,hperp⟩:=subsetCentral_pair_bounds e t ht hsum r k hr hn hkr κ hκ hκ1 hκ2 hd
  have hperpx:∀ z:Form (2*n) 2,IsUnit z→inner z v=0→‖twoFormLower z (q j)‖≤C:=by
    intro z hz hz'
    have H:=hperp z hz hz'
    change ‖twoFormLower z (q (k+1))‖≤_ at H
    rwa [hk] at H
  have hR:0<R:=(transport_particleR_min (by omega:0<r) (by omega:r<n)).1
  have hlower':‖twoFormLower v (q (j+1))-(d:ℂ) • q j‖≤B:=by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact hlower
  have H:=subset_shift_pair_residual w v hw hv (q j) (q (j+1)) hq R d B C hR (by positivity) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hcreate hlower' hperpx hperpy
  have hz:Real.sqrt (normSq z)≤Real.sqrt μ:=Real.sqrt_le_sqrt hAlign
  have hC:0≤C:=Real.sqrt_nonneg _
  have hCp:C≤Real.sqrt (C^2+1):=by apply le_of_sq_le_sq _ (Real.sqrt_nonneg _); rw [Real.sq_sqrt (by positivity)]; linarith
  have hE1:‖P (q j)-b • q (j+1)‖≤E:=by
    apply H.1.trans
    unfold E
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)).trans (by linarith [Real.sqrt_nonneg (24*κ/(r:ℝ))])
  have hE2:‖star P (q (j+1))-star b • q j‖≤E:=by
    apply H.2.trans
    unfold E
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have H2:=mul_le_mul hCp hz (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  obtain ⟨_,_,hNz⟩:=subset_unit_split w v hw hv
  change normSq z=1-‖a‖^2 at hNz
  have ha:1/2≤‖a‖:=by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change normSq z≤μ at hAlign
    nlinarith only [hAlign,hNz,hμ1]
  have ha1:‖a‖≤1:=by apply le_of_sq_le_sq _ zero_le_one; nlinarith [normSq_nonneg z]
  have hsc:=subsetCentral_rate_bound n r j hr hn hwin κ hκ d hscale
  rw [abs_le] at hsc
  have hdl:1/2≤d/Real.sqrt R:=by linarith [hsc.1]
  have hdu:d/Real.sqrt R≤3/2:=by linarith [hsc.2]
  have hb:1/4≤‖b‖:=by
    unfold b
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    nlinarith only [mul_le_mul ha hdl (by norm_num :0≤(1/2:ℝ)) (norm_nonneg _)]
  have hb2:‖b‖≤2:=by
    unfold b
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    nlinarith only [mul_le_mul ha1 hdu (by linarith) zero_le_one]
  have hwin':|((j+1:ℕ):ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+3:=by
    push_cast
    rw [show (j:ℝ)+1-(r:ℝ)=(j:ℝ)-(r:ℝ)+1 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have hκcap:=subsetCentral_kappa_cap n r (j+1) hr hn (by omega) hwin'
  have Hpol:=subset_grade_polar w hw R hR j hjn hκcap (q j) (q (j+1)) (gradeProject_fix _) (gradeProject_fix _) b hb hb2 E (by unfold E B C subsetPerpConstant; positivity) hE1 hE2
  have Hphase:=subset_phase_mul_pos a (d/Real.sqrt R) (by linarith) (by linarith)
  change b/(‖b‖:ℂ)=a/(‖a‖:ℂ) ∧ star b/(‖b‖:ℂ)=star a/(‖a‖:ℂ) at Hphase
  rw [Hphase.1,Hphase.2] at Hpol
  exact Hpol

end YangEvenCuts
