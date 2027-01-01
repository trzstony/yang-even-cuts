import YangEvenCuts.SubsetFrameGram
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 600000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem subsetCentered_expect_real (A:E→ₗ[ℂ] E) (hA:A.IsSymmetric) (x:E):
    (starRingEnd ℂ) (Inner.inner ℂ x (A x))=Inner.inner ℂ x (A x):=by
  rw [inner_conj_symm]
  exact hA x x

theorem subsetCentered_closeness (A:E→ₗ[ℂ] E) (hA:A.IsSymmetric)
    (q Q:E) (hq:‖q‖=1) (hQ:‖Q‖=1) (ζ:ℂ) (hζ:‖ζ‖=1) (M:ℝ)
    (hqA:‖A q-(Inner.inner ℂ q (A q)) • q‖≤M)
    (hQA:‖A Q-(Inner.inner ℂ Q (A Q)) • Q‖≤M):
    ‖Inner.inner ℂ Q (A Q)-Inner.inner ℂ q (A q)‖*‖Inner.inner ℂ q Q‖≤
      2*M*‖Q-ζ • q‖:=by
  let a:=Inner.inner ℂ q (A q)
  let b:=Inner.inner ℂ Q (A Q)
  let u:=A q-a • q
  let v:=A Q-b • Q
  have ha:(starRingEnd ℂ) a=a:=subsetCentered_expect_real A hA q
  have hu:Inner.inner ℂ q u=0:=by
    unfold u
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hq]
    simp [a]
  have hv:Inner.inner ℂ Q v=0:=by
    unfold v
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hQ]
    simp [b]
  have hu':Inner.inner ℂ u q=0:=by rw [←inner_conj_symm,hu,map_zero]
  have h1:(b-a)*Inner.inner ℂ q Q=Inner.inner ℂ u Q-Inner.inner ℂ q v:=by
    unfold u v
    rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,ha,hA q Q]
    ring
  have h2:Inner.inner ℂ u Q=Inner.inner ℂ u (Q-ζ • q):=by
    rw [inner_sub_right,inner_smul_right,hu',mul_zero,sub_zero]
  have hnz:‖star ζ‖=1:=by simpa using hζ
  have hz:(starRingEnd ℂ) ζ*ζ=1:=by rw [Complex.conj_mul',hζ]; norm_num
  have h3:Inner.inner ℂ q v=ζ * Inner.inner ℂ (ζ • q-Q) v:=by
    rw [inner_sub_left,inner_smul_left,hv,sub_zero,←mul_assoc,mul_comm ζ ((starRingEnd ℂ) ζ),hz,one_mul]
  change ‖b-a‖*‖Inner.inner ℂ q Q‖≤_
  rw [←norm_mul,h1,h2,h3]
  calc
    _ ≤ ‖Inner.inner ℂ u (Q-ζ • q)‖+‖ζ*Inner.inner ℂ (ζ • q-Q) v‖ :=norm_sub_le _ _
    _ ≤ M*‖Q-ζ • q‖+M*‖Q-ζ • q‖ :=by
      rw [norm_mul,hζ,one_mul]
      apply add_le_add
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hqA (norm_nonneg _))
      · calc
          _ ≤ ‖ζ • q-Q‖*‖v‖:=norm_inner_le_norm _ _
          _ = ‖Q-ζ • q‖*‖v‖:=by rw [norm_sub_rev]
          _ ≤ _ :=by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hQA (norm_nonneg _)
    _ = _ :=by ring

end YangEvenCuts
