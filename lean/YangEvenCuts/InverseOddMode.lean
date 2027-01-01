import YangEvenCuts.InverseOddCoordinates
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseMode_conj_ann (e:Frame (2*n)) (i:Fin (2*n)):
    frameExteriorMap e*Reused.ann i*star (frameExteriorMap e)=frameAnn e i:=by
  apply LinearMap.ext
  intro x
  simp only [mul_apply_eq_comp,frameExteriorMap_ann,inverseMode_star,inverseModeFrame_inverse]

theorem inverseMode_conj_cre (e:Frame (2*n)) (i:Fin (2*n)):
    frameExteriorMap e*Reused.cre i*star (frameExteriorMap e)=star (frameAnn e i):=by
  apply LinearMap.ext
  intro x
  simp only [mul_apply_eq_comp,frameExteriorMap_cre,inverseMode_star,inverseModeFrame_inverse]

theorem inverseOdd_mode_conj (e:Frame (2*n)) (A:MajoranaOp (2*n)) (hA:A∈inverseOddSpan (2*n)):
    frameExteriorMap e*A*star (frameExteriorMap e)∈inverseOddSpan (2*n):=by
  obtain ⟨a,c,rfl⟩:=inverseOdd_repr A hA
  unfold inverseOddOp
  simp only [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,inverseMode_conj_ann,inverseMode_conj_cre]
  apply (inverseOddSpan (2*n)).add_mem
  · apply (inverseOddSpan (2*n)).sum_mem
    intro i _
    apply (inverseOddSpan (2*n)).smul_mem
    unfold frameAnn
    exact (inverseOddSpan (2*n)).sum_mem (fun j _=>(inverseOddSpan (2*n)).smul_mem _ (inverseOdd_ann j))
  · apply (inverseOddSpan (2*n)).sum_mem
    intro i _
    apply (inverseOddSpan (2*n)).smul_mem
    apply inverseOdd_star
    unfold frameAnn
    exact (inverseOddSpan (2*n)).sum_mem (fun j _=>(inverseOddSpan (2*n)).smul_mem _ (inverseOdd_ann j))

end YangEvenCuts
