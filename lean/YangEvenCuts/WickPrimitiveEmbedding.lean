import YangEvenCuts.WickOmega
import YangEvenCuts.PrimitiveProjection
import YangEvenCuts.PhysicalStartingState
import YangEvenCuts.WickCovarianceIdentity

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d j:ℕ}

theorem wickOmega_gauge (x:CopyFock (Fin d)) :
    wickOmega d (gaugeIdentify d x)=-(gaugeIdentify d (primitiveC d x)):=by
  apply ext_inner_left ℂ
  intro z
  obtain ⟨y,rfl⟩:=(gaugeIdentify d).surjective z
  have hs:star (wickOmega d) (gaugeIdentify d y)=-(gaugeIdentify d (primitiveU d y)):=by
    rw [wickOmega,star_sum,LinearMap.sum_apply,primitiveU_sum,LinearMap.sum_apply,map_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [wickOmegaPair_star,star_star,physicalPairCre_gauge]
  rw [←LinearMap.adjoint_inner_left,←LinearMap.star_eq_adjoint,hs,inner_neg_left,gaugeIdentify_inner,inner_neg_right,gaugeIdentify_inner]
  rw [←primitiveC_star,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left]

noncomputable def wickPrimitiveCoeff (x:CopyFock (Fin d)) (j:ℕ) : Form (d+d) (2*j) :=
  fun I=>gaugeIdentify d x I.val

theorem wickPrimitiveCoeff_embed (x:CopyFock (Fin d)) (hx:MatrixLevel j x) :
    gradeEmbed (wickPrimitiveCoeff x j)=gaugeIdentify d x := by
  ext U
  rw [gradeEmbed_at]
  by_cases h:U.card=2*j
  · rw [dif_pos h]; rfl
  · rw [dif_neg h,←blockUnion_split U,gaugeIdentify_apply]
    have he:¬((blockLeft U).card=j∧(blockRight U).card=j):=by
      intro hh
      apply h
      rw [←blockUnion_split U,blockUnion_card,hh.1,hh.2]
      omega
    rw [hx _ _ he,mul_zero]

theorem wickPrimitiveCoeff_norm (x:CopyFock (Fin d)) (hx:MatrixLevel j x) :
    ‖gradeEmbed (wickPrimitiveCoeff x j)‖=‖x‖:=by
  rw [wickPrimitiveCoeff_embed x hx]
  have hh:=gaugeIdentify_normSq x
  nlinarith [norm_nonneg (gaugeIdentify d x),norm_nonneg x]

theorem wickPrimitiveCoeff_covariance (b:ℝ) (x:CopyFock (Fin d)) (hx:MatrixLevel j x) (hC:primitiveC d x=0) :
    wickFock b (gradeEmbed (wickPrimitiveCoeff x j))=wickFock 0 (gaugeIdentify d x):=by
  rw [wickPrimitiveCoeff_embed x hx,wickCovariance_exp]
  congr 1
  have hzero:wickOmega d (gaugeIdentify d x)=0:=by rw [wickOmega_gauge,hC,map_zero,neg_zero]
  obtain ⟨N,hN⟩:=wickCov_nilpotent (d:=d) b
  have hN':((-(b:ℂ)) • wickOmega d)^(N+1)=0:=by rw [pow_succ,hN,zero_mul]
  rw [wickCovExp,IsNilpotent.exp_eq_sum hN',LinearMap.sum_apply,Finset.sum_range_succ']
  have hz(i:ℕ):(((-(b:ℂ)) • wickOmega d)^(i+1)) (gaugeIdentify d x)=0:=by
    rw [pow_succ,mul_apply_eq_comp,LinearMap.smul_apply,hzero,smul_zero,map_zero]
  simp only [LinearMap.smul_apply,hz,smul_zero,Finset.sum_const_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,pow_zero,one_apply_eq_self,zero_add]

end
end YangEvenCuts
