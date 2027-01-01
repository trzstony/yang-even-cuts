import YangEvenCuts.SubsetOneBodyOffdiagNorm
import YangEvenCuts.WickClassOneBodyRMS
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 550000
variable {n:ℕ}

theorem subsetOneBody_inner_trace (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (x:PlaneFock n):
    Inner.inner ℂ x (physicalOneBody H x)=Matrix.trace (H*inverseOneBodyGram x):=by
  unfold physicalOneBody Matrix.trace
  simp only [LinearMap.sum_apply,inner_sum,LinearMap.smul_apply,inner_smul_right,mul_apply_eq_comp,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Reused.star_ann,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  rfl

theorem subsetOneBody_center_mean (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (hH:H.IsHermitian)
    (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ) (he:0<subsetElem Finset.univ t j):
    let z:=fun i:Fin n=>(H (evenCoord i) (evenCoord i)).re+(H (oddCoord i) (oddCoord i)).re
    let μ:=∑ i:Fin n,z i*subsetInclusion Finset.univ t j {i}
    Matrix.trace (H*inverseOneBodyGram (subsetQ t j))=(μ:ℂ):=by
  dsimp only
  change (∑ i:Fin (2*n),∑ k:Fin (2*n),H i k*inverseOneBodyGram (subsetQ t j) k i) = _
  have H1 (i:Fin (2*n)):(∑ k:Fin (2*n),H i k*inverseOneBodyGram (subsetQ t j) k i)=H i i*inverseOneBodyGram (subsetQ t j) i i:=by
    rw [Finset.sum_eq_single i]
    · intro k hk hki
      rw [subsetQ_oneBody_offdiag t j k i hki,mul_zero]
    · simp
  simp_rw [H1]
  have hs:(∑ i:Fin (2*n),H i i*inverseOneBodyGram (subsetQ t j) i i)=
    ∑ p:Bool×Fin n,H (coord p.1 p.2) (coord p.1 p.2)*inverseOneBodyGram (subsetQ t j) (coord p.1 p.2) (coord p.1 p.2):=by
    symm
    exact (subsetCoordEquiv n).sum_comp (fun i : Fin (2*n) => H i i * inverseOneBodyGram (subsetQ t j) i i)
  rw [hs,Fintype.sum_prod_type,Fintype.sum_bool]
  rw [←Finset.sum_add_distrib]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [subsetQ_oneBody_diag t ht j he true i,subsetQ_oneBody_diag t ht j he false i]
  have hd (k:Fin (2*n)):H k k=((H k k).re:ℂ):=by
    have HH:=congrFun (congrFun hH k) k
    change star (H k k)=H k k at HH
    apply Complex.ext
    · simp
    · have HIm:=congrArg Complex.im HH
      rw [Complex.star_def,Complex.conj_im] at HIm
      simp only [Complex.ofReal_im]; linarith
  rw [hd (coord true i),hd (coord false i)]
  simp [coord] <;> ring

end YangEvenCuts
