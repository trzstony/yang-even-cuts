import YangEvenCuts.SubsetCenteredCloseness
import YangEvenCuts.SubsetFrameCovariance
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 650000
variable {n:ℕ}

theorem subsetGram_closeness (e f:Frame (2*n)) (t w:Fin n→ℝ)
    (ht:∀ i,0≤t i) (hw:∀ i,0≤w i) (j k:ℕ)
    (he:0<subsetElem Finset.univ t j) (hf:0<subsetElem Finset.univ w k)
    (ζ:ℂ) (hζ:‖ζ‖=1):
    let Q:=frameExteriorMap e (subsetQ t j)
    let q:=frameExteriorMap f (subsetQ w k)
    Real.sqrt (wickHSsq (inverseOneBodyGram Q-inverseOneBodyGram q))*‖Inner.inner ℂ q Q‖≤4*‖Q-ζ • q‖:=by
  dsimp only
  let Q:=frameExteriorMap e (subsetQ t j)
  let q:=frameExteriorMap f (subsetQ w k)
  let H:=inverseOneBodyGram Q-inverseOneBodyGram q
  let d:=Real.sqrt (wickHSsq H)
  have hH:H.IsHermitian:=(inverseOneBodyGram_hermitian Q).sub (inverseOneBodyGram_hermitian q)
  have hQ:‖Q‖=1:=by unfold Q; rw [frameExteriorMap_norm,subsetQ_norm t ht j he]
  have hq:‖q‖=1:=by unfold q; rw [frameExteriorMap_norm,subsetQ_norm w hw k hf]
  have hd:0≤d:=Real.sqrt_nonneg _
  have hd2:d^2=wickHSsq H:=Real.sq_sqrt (wickHSsq_nonneg H)
  have hAq:‖physicalOneBody H q-(Inner.inner ℂ q (physicalOneBody H q)) • q‖≤2*d:=by
    rw [subsetOneBody_inner_trace]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hd2]
    norm_num only [show (2:ℝ)^2=4 by norm_num]; exact subsetFrame_covariance f H hH w hw k hf
  have hAQ:‖physicalOneBody H Q-(Inner.inner ℂ Q (physicalOneBody H Q)) • Q‖≤2*d:=by
    rw [subsetOneBody_inner_trace]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hd2]
    norm_num only [show (2:ℝ)^2=4 by norm_num]; exact subsetFrame_covariance e H hH t ht j he
  have hc:=subsetCentered_closeness (physicalOneBody H) (physicalOneBody_symmetric H hH) q Q hq hQ ζ hζ (2*d) hAq hAQ
  rw [subsetOneBody_inner_trace,subsetOneBody_inner_trace,←Matrix.trace_sub,←mul_sub] at hc
  change ‖Matrix.trace (H*H)‖*‖Inner.inner ℂ q Q‖≤_ at hc
  have hh:wickHSsq H≤‖Matrix.trace (H*H)‖:=by
    rw [hermitian_HS_trace hH]
    exact Complex.re_le_norm _
  have hfinal:=le_trans (mul_le_mul_of_nonneg_right hh (norm_nonneg (Inner.inner ℂ q Q))) hc
  rw [←hd2] at hfinal
  change d*‖Inner.inner ℂ q Q‖≤_
  by_cases hz:d=0
  · rw [hz,zero_mul]; positivity
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hd (Ne.symm hz))
  nlinarith only [hfinal]

end YangEvenCuts
