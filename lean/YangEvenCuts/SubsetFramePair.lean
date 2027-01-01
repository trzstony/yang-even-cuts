import YangEvenCuts.SubsetFrameOperators
import YangEvenCuts.SubsetPairCreation
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem subset_frame_pair_creation (e:Frame (2*n)) (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ)
    (he:0<subsetElem Finset.univ t j) (he':0<subsetElem Finset.univ t (j+1)):
    let v:=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))
    let d:=((j+1:ℕ):ℝ)*Real.sqrt (subsetElem Finset.univ t (j+1)/subsetElem Finset.univ t j)
    star (twoFormLower v) (gradeEmbed (Q v j))=(d:ℂ) • gradeEmbed (Q v (j+1)):=by
  dsimp only
  rw [subset_frame_Q,subset_frame_Q,←subset_frame_creation,subsetPair_creation t ht j he he',map_smul]

theorem subset_frame_pair_lower (e:Frame (2*n)) (t:Fin n→ℝ) (ht:∀ i,0≤t i) (hsum:∑ i,t i=1)
    (hn:0<n) (j:ℕ) (hj:j<n) (hj2:3*j≤2*n)
    (he:0<subsetElem Finset.univ t j) (he':0<subsetElem Finset.univ t (j+1))
    (hnext:((n.choose (j+1):ℝ)*(1/(n:ℝ))^(j+1))/2≤subsetElem Finset.univ t (j+1)):
    let v:=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))
    let d:=((j+1:ℕ):ℝ)*Real.sqrt (subsetElem Finset.univ t (j+1)/subsetElem Finset.univ t j)
    ‖twoFormLower v (gradeEmbed (Q v (j+1)))-(d:ℂ) • gradeEmbed (Q v j)‖^2≤
      12*((j:ℝ)+1)*subsetDeviation Finset.univ (1/(n:ℝ)) t:=by
  dsimp only
  rw [subset_frame_Q,subset_frame_Q,←subset_frame_lower,←map_smul,←map_sub,frameExteriorMap_norm]
  exact subsetPairLower_error_bound t ht hsum hn j hj hj2 he he' hnext

end YangEvenCuts
