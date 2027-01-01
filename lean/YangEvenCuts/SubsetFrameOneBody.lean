import YangEvenCuts.SubsetFrameGram
import YangEvenCuts.InverseOddMode
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace Matrix
set_option maxHeartbeats 450000
variable {n:ℕ}

theorem subsetFrameOneBody_push_apply (e:Frame (2*n)) (K:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (x:PlaneFock n):
    frameExteriorMap e (physicalOneBody K x) =
      physicalOneBody (subsetFrameMatrix e * K * (subsetFrameMatrix e)ᴴ) (frameExteriorMap e x):=by
  let U:=subsetFrameMatrix e
  let y:=frameExteriorMap e x
  unfold physicalOneBody
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,mul_apply_eq_comp,map_sum,map_smul,frameExteriorMap_cre,frameExteriorMap_ann]
  change (∑ i:Fin (2*n),∑ j:Fin (2*n),K i j • (star (frameAnn e i) (frameAnn e j y))) = _
  have h : ∀ i j:Fin (2*n),star (frameAnn e i) (frameAnn e j y)=
      ∑ a:Fin (2*n),∑ b:Fin (2*n),(U a i * star (U b j)) • (Reused.cre a (Reused.ann b y)) := by
    intro i j
    rw [frameAnn_star]
    simp only [Reused.star_ann,frameAnn,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a ha
    apply Finset.sum_congr rfl; intro b hb
    congr 1
    unfold U subsetFrameMatrix
    ring
  have hsum : (∑ i:Fin (2*n),∑ j:Fin (2*n),K i j • (star (frameAnn e i) (frameAnn e j y))) =
    (∑ i:Fin (2*n),∑ j:Fin (2*n),∑ a:Fin (2*n),∑ b:Fin (2*n),
    (K i j * (U a i * star (U b j))) • (Reused.cre a (Reused.ann b y))) := by
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    rw [h i j,Finset.smul_sum]
    apply Finset.sum_congr rfl; intro a ha
    simp only [Finset.smul_sum,smul_smul]
  rw [hsum]
  change _ = ∑ a:Fin (2*n),∑ b:Fin (2*n), (U*K*Uᴴ) a b • (Reused.cre a (Reused.ann b y))
  calc
    _ = ∑ i:Fin (2*n),∑ a:Fin (2*n),∑ j:Fin (2*n),∑ b:Fin (2*n),
        (K i j * (U a i * star (U b j))) • (Reused.cre a (Reused.ann b y)) := by
      apply Finset.sum_congr rfl; intro i hi; rw [Finset.sum_comm]
    _ = ∑ a:Fin (2*n),∑ i:Fin (2*n),∑ j:Fin (2*n),∑ b:Fin (2*n),
        (K i j * (U a i * star (U b j))) • (Reused.cre a (Reused.ann b y)) := Finset.sum_comm
    _ = ∑ a:Fin (2*n),∑ i:Fin (2*n),∑ b:Fin (2*n),∑ j:Fin (2*n),
        (K i j * (U a i * star (U b j))) • (Reused.cre a (Reused.ann b y)) := by
      apply Finset.sum_congr rfl; intro a ha
      apply Finset.sum_congr rfl; intro i hi; rw [Finset.sum_comm]
    _ = ∑ a:Fin (2*n),∑ b:Fin (2*n),∑ i:Fin (2*n),∑ j:Fin (2*n),
        (K i j * (U a i * star (U b j))) • (Reused.cre a (Reused.ann b y)) := by
      apply Finset.sum_congr rfl; intro a ha; rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl; intro a ha
      apply Finset.sum_congr rfl; intro b hb
      simp_rw [←Finset.sum_smul]
      congr 1
      change _ = ∑ j:Fin (2*n),(∑ i:Fin (2*n),U a i*K i j)*star (U b j)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i hi; ring

end YangEvenCuts
