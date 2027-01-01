import YangEvenCuts.SubsetFrameCovariance
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace Matrix
set_option maxHeartbeats 400000
variable {n:ℕ}

theorem subsetGram_deviation (e:Frame (2*n)) (t:Fin n→ℝ) (ht:∀ i,0≤t i)
    (j:ℕ) (he:0<subsetElem Finset.univ t j) (m:ℝ):
    wickHSsq (inverseOneBodyGram (frameExteriorMap e (subsetQ t j))-(m:ℂ) • 1)=
      2*subsetDeviation Finset.univ m (fun i=>subsetInclusion Finset.univ t j {i}):=by
  let U:=subsetFrameMatrix e
  let G:=inverseOneBodyGram (frameExteriorMap e (subsetQ t j))
  let D:=inverseOneBodyGram (subsetQ t j)
  let H:=G-(m:ℂ) • (1:Matrix (Fin (2*n)) (Fin (2*n)) ℂ)
  have hscalar:((m:ℂ) • (1:Matrix (Fin (2*n)) (Fin (2*n)) ℂ)).IsHermitian:=by
    apply Matrix.IsHermitian.smul Matrix.isHermitian_one
    exact Complex.conj_ofReal _
  have hH:H.IsHermitian:=(inverseOneBodyGram_hermitian _).sub hscalar
  have hpull:Uᴴ*H*U=D-(m:ℂ) • 1:=by
    unfold H
    rw [Matrix.mul_sub,Matrix.sub_mul,subsetFrameGram_pull,Matrix.mul_smul,Matrix.smul_mul,mul_one,subsetFrameMatrix_left]
  change wickHSsq H=_
  rw [←subsetFrameMatrix_HS e H hH,hpull]
  unfold wickHSsq
  have hsum : ∀ i:Fin (2*n), (∑ k:Fin (2*n),‖(D-(m:ℂ) • 1) i k‖^2)=‖D i i-(m:ℂ)‖^2:=by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [Matrix.sub_apply,Matrix.smul_apply]
    · intro k hk hki
      rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne (Ne.symm hki),smul_zero,sub_zero]
      unfold D
      rw [subsetQ_oneBody_offdiag t j i k (Ne.symm hki),norm_zero,zero_pow (by norm_num)]
    · simp
  simp_rw [hsum]
  rw [←(subsetCoordEquiv n).sum_comp (fun i:Fin (2*n)=>‖D i i-(m:ℂ)‖^2),Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ i:Fin n,‖D (coord true i) (coord true i)-(m:ℂ)‖^2)+(∑ i:Fin n,‖D (coord false i) (coord false i)-(m:ℂ)‖^2)=_
  have hval (b:Bool) (i:Fin n):‖D (coord b i) (coord b i)-(m:ℂ)‖^2=(subsetInclusion Finset.univ t j {i}-m)^2:=by
    unfold D
    rw [subsetQ_oneBody_diag t ht j he b i,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [show (∑ i:Fin n,‖D (coord true i) (coord true i)-(m:ℂ)‖^2)=subsetDeviation Finset.univ m (fun i=>subsetInclusion Finset.univ t j {i}) from Finset.sum_congr rfl (fun i _=>hval true i)]
  rw [show (∑ i:Fin n,‖D (coord false i) (coord false i)-(m:ℂ)‖^2)=subsetDeviation Finset.univ m (fun i=>subsetInclusion Finset.univ t j {i}) from Finset.sum_congr rfl (fun i _=>hval false i)]
  ring

end YangEvenCuts
