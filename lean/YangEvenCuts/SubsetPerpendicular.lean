import YangEvenCuts.SubsetTwoFormSplit
import YangEvenCuts.SubsetFrameOperators
import YangEvenCuts.TwoFormCommutator
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem subset_perp_coordinate (t:Fin n→ℝ) (w:Form (2*n) 2) (M:ℝ)
    (ht:∀ i,0≤t i) (hM:∀ i,t i≤M) (hM0:0≤M) (hsum:∑ i,t i=1)
    (hn:4≤n) (j:ℕ) (hj:1≤j) (hj':j<n) (hj2:3*j≤2*n)
    (he:0<subsetElem Finset.univ t j) (he':0<subsetElem Finset.univ t (j+1))
    (hprev:((n.choose j:ℝ)*(1/(n:ℝ))^j)/2≤subsetElem Finset.univ t j)
    (hnext:((n.choose (j+1):ℝ)*(1/(n:ℝ))^(j+1))/2≤subsetElem Finset.univ t (j+1))
    (hw: normSq w≤1) (hperp:inner w (inversePairForm (fun i=>Real.sqrt (t i)))=0):
    ‖twoFormLower w (subsetQ t (j+1))‖^2≤
      24*((j:ℝ)+1)*M*(2+(2*Real.exp 3*(j:ℝ))^2*subsetDeviation Finset.univ (1/(n:ℝ)) t)+2:=by
  let z:=fun i:Fin n=>w (subsetPairIdx i)
  have hz:∑ i,star (z i)*(Real.sqrt (t i):ℂ)=0:=by rwa [subsetTwoForm_inner] at hperp
  have hZ:∑ i,‖z i‖^2≤1:=(subsetTwoForm_pair_norm w).trans hw
  have hp:=subsetComplexPairLower_bound t z M ht hM hM0 hsum hn j hj hj' hj2 he he' hprev hnext hz hZ
  have hc:‖twoFormLower (subsetCrossForm w) (subsetQ t (j+1))‖^2≤1:=(subsetCrossLower_norm t w (j+1) ht he').trans ((subsetTwoForm_cross_norm w).trans hw)
  let x:=twoFormLower (subsetComplexPairForm z) (subsetQ t (j+1))
  let y:=twoFormLower (subsetCrossForm w) (subsetQ t (j+1))
  have hsplit:twoFormLower w (subsetQ t (j+1))=x+y:=by
    conv_lhs => rw [subsetTwoForm_split w]
    rw [twoFormLower_add,LinearMap.add_apply]
  rw [hsplit]
  have htri:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  change ‖x‖^2≤_ at hp
  change ‖y‖^2≤1 at hc
  nlinarith only [htri,hp,hc,sq_nonneg (‖x‖-‖y‖)]

theorem subset_perp_frame (e:Frame (2*n)) (t:Fin n→ℝ) (w:Form (2*n) 2) (M:ℝ)
    (ht:∀ i,0≤t i) (hM:∀ i,t i≤M) (hM0:0≤M) (hsum:∑ i,t i=1)
    (hn:4≤n) (j:ℕ) (hj:1≤j) (hj':j<n) (hj2:3*j≤2*n)
    (he:0<subsetElem Finset.univ t j) (he':0<subsetElem Finset.univ t (j+1))
    (hprev:((n.choose j:ℝ)*(1/(n:ℝ))^j)/2≤subsetElem Finset.univ t j)
    (hnext:((n.choose (j+1):ℝ)*(1/(n:ℝ))^(j+1))/2≤subsetElem Finset.univ t (j+1))
    (hw: normSq w≤1) (hperp:inner w (frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i))))=0):
    ‖twoFormLower w (gradeEmbed (Q (frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))) (j+1)))‖^2≤
      24*((j:ℝ)+1)*M*(2+(2*Real.exp 3*(j:ℝ))^2*subsetDeviation Finset.univ (1/(n:ℝ)) t)+2:=by
  obtain ⟨u,rfl⟩:=frameExteriorForm_surjective e 2 w
  rw [frameExteriorForm_normSq] at hw
  rw [←gradeEmbed_inner,frameExteriorForm_embed,frameExteriorForm_embed,frameExteriorMap_inner,gradeEmbed_inner] at hperp
  rw [subset_frame_Q,←subset_frame_lower,frameExteriorMap_norm]
  exact subset_perp_coordinate t u M ht hM hM0 hsum hn j hj hj' hj2 he he' hprev hnext hw hperp

end YangEvenCuts
