import YangEvenCuts.SubsetFrameOneBody
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace Matrix
set_option maxHeartbeats 180000
variable {n:ℕ}

theorem subsetFrameOneBody_transport (e:Frame (2*n)) (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (x:PlaneFock n):
    physicalOneBody H (frameExteriorMap e x)=
      frameExteriorMap e (physicalOneBody ((subsetFrameMatrix e)ᴴ*H*subsetFrameMatrix e) x):=by
  let U:=subsetFrameMatrix e
  have hk:U*(Uᴴ*H*U)*Uᴴ=H:=by
    calc
      _ = (U*Uᴴ)*H*(U*Uᴴ):=by noncomm_ring
      _ = _ := by rw [show U*Uᴴ=1 from subsetFrameMatrix_right e,one_mul,mul_one]
  have hh:=subsetFrameOneBody_push_apply e (Uᴴ*H*U) x
  change _ = physicalOneBody (U*(Uᴴ*H*U)*Uᴴ) (frameExteriorMap e x) at hh
  exact (congrArg (fun M=>physicalOneBody M (frameExteriorMap e x)) hk).symm.trans hh.symm

theorem subsetFrame_covariance (e:Frame (2*n)) (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (hH:H.IsHermitian)
    (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ) (he:0<subsetElem Finset.univ t j):
    let x:=frameExteriorMap e (subsetQ t j)
    ‖physicalOneBody H x-Matrix.trace (H*inverseOneBodyGram x) • x‖^2≤4*wickHSsq H:=by
  dsimp only
  let U:=subsetFrameMatrix e
  let K:=Uᴴ*H*U
  have hK:K.IsHermitian:=Matrix.isHermitian_conjTranspose_mul_mul U hH
  have htrace:Matrix.trace (H*inverseOneBodyGram (frameExteriorMap e (subsetQ t j)))=
      Matrix.trace (K*inverseOneBodyGram (subsetQ t j)):=by
    rw [subsetFrameGram_push e (subsetQ t j)]
    change Matrix.trace (H*(U*inverseOneBodyGram (subsetQ t j)*Uᴴ)) = _
    rw [←Matrix.mul_assoc H (U*inverseOneBodyGram (subsetQ t j)) Uᴴ,←Matrix.mul_assoc H U (inverseOneBodyGram (subsetQ t j)),Matrix.trace_mul_cycle]
    change Matrix.trace (Uᴴ*(H*U)*inverseOneBodyGram (subsetQ t j)) = Matrix.trace (K*inverseOneBodyGram (subsetQ t j))
    rw [←Matrix.mul_assoc Uᴴ H U]
  rw [subsetFrameOneBody_transport e H (subsetQ t j),htrace]
  change ‖frameExteriorMap e (physicalOneBody K (subsetQ t j))-Matrix.trace (K*inverseOneBodyGram (subsetQ t j)) • frameExteriorMap e (subsetQ t j)‖^2≤_
  rw [←map_smul (frameExteriorMap e),←map_sub (frameExteriorMap e),frameExteriorMap_norm]
  rw [←subsetFrameMatrix_HS e H hH]
  change _≤4*wickHSsq K
  rw [subsetOneBody_center_mean K hK t ht j he]
  unfold wickHSsq
  rw [←Fintype.sum_prod_type (fun p : Fin (2*n)×Fin (2*n)=>‖K p.1 p.2‖^2)]
  exact subsetOneBody_covariance_coord K hK t ht j he

end YangEvenCuts
