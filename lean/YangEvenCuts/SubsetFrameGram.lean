import YangEvenCuts.SubsetOneBodyExpect
import YangEvenCuts.FrameOneBodyTrace
import YangEvenCuts.InverseMode
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace Matrix
set_option maxHeartbeats 700000
variable {n:ℕ}

noncomputable def subsetFrameMatrix (e:Frame (2*n)):Matrix (Fin (2*n)) (Fin (2*n)) ℂ :=
  fun i j=>e.vec j (singletonIndex i)

theorem subsetFrameMatrix_left (e:Frame (2*n)):
    (subsetFrameMatrix e)ᴴ * subsetFrameMatrix e=1:=by
  classical
  ext i j
  change (∑ k:Fin (2*n),star (e.vec i (singletonIndex k))*e.vec j (singletonIndex k))=_
  rw [frameCoord_inner,Matrix.one_apply]

theorem subsetFrameMatrix_right (e:Frame (2*n)):
    subsetFrameMatrix e * (subsetFrameMatrix e)ᴴ=1:=
  mul_eq_one_comm.mp (subsetFrameMatrix_left e)

theorem subsetFrameGram_pull (e:Frame (2*n)) (x:PlaneFock n):
    (subsetFrameMatrix e)ᴴ * inverseOneBodyGram (frameExteriorMap e x) * subsetFrameMatrix e =
      inverseOneBodyGram x:=by
  ext i j
  let y:=frameExteriorMap e x
  change (∑ l:Fin (2*n),(∑ k:Fin (2*n),star (e.vec i (singletonIndex k))*inverseOneBodyGram y k l)*e.vec j (singletonIndex l))=_
  rw [show inverseOneBodyGram x i j=Inner.inner ℂ (Reused.ann j x) (Reused.ann i x) from rfl]
  rw [←frameExteriorMap_inner e,frameExteriorMap_ann,frameExteriorMap_ann]
  change _=Inner.inner ℂ (frameAnn e j y) (frameAnn e i y)
  unfold frameAnn
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,inner_sum,inner_smul_left,inner_smul_right,starRingEnd_apply,star_star,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro k hk
  unfold inverseOneBodyGram
  ring

theorem subsetFrameGram_push (e:Frame (2*n)) (x:PlaneFock n):
    inverseOneBodyGram (frameExteriorMap e x) =
      subsetFrameMatrix e * inverseOneBodyGram x * (subsetFrameMatrix e)ᴴ:=by
  rw [←subsetFrameGram_pull e x]
  calc
    _ = (subsetFrameMatrix e * (subsetFrameMatrix e)ᴴ) * inverseOneBodyGram (frameExteriorMap e x) *
      (subsetFrameMatrix e * (subsetFrameMatrix e)ᴴ) := by rw [subsetFrameMatrix_right,one_mul,mul_one]
    _ = _ := by noncomm_ring

theorem subsetFrameMatrix_HS (e:Frame (2*n)) (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (h:H.IsHermitian):
    wickHSsq ((subsetFrameMatrix e)ᴴ*H*subsetFrameMatrix e)=wickHSsq H:=by
  let U:=subsetFrameMatrix e
  have hK:(Uᴴ*H*U).IsHermitian:=Matrix.isHermitian_conjTranspose_mul_mul U h
  rw [hermitian_HS_trace hK,hermitian_HS_trace h]
  have he:(Uᴴ*H*U)*(Uᴴ*H*U)=Uᴴ*H*(U*Uᴴ)*H*U:=by noncomm_ring
  change (Matrix.trace ((Uᴴ*H*U)*(Uᴴ*H*U))).re=_
  rw [he,subsetFrameMatrix_right e,mul_one,Matrix.trace_mul_cycle,←Matrix.mul_assoc U Uᴴ H,subsetFrameMatrix_right e,one_mul]
end YangEvenCuts
