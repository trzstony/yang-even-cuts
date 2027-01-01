import YangEvenCuts.SubsetReturnGrade
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem subsetBest_phase_close (x q Q:E) (hx:‖x‖=1) (hq:‖q‖=1) (hQ:‖Q‖=1)
    (η:ℝ) (hη:0≤η) (ξ:ℂ) (hξ:‖ξ‖=1)
    (hclose:‖x-ξ • q‖≤η)
    (hqual:‖Inner.inner ℂ q x‖≤‖Inner.inner ℂ Q x‖):
    ∃ ζ:ℂ,‖ζ‖=1 ∧ ‖Q-ζ • q‖≤η+Real.sqrt (2*η):=by
  have hinner:1-η≤‖Inner.inner ℂ q x‖:=by
    have H:Inner.inner ℂ q (x-ξ • q)=Inner.inner ℂ q x-ξ:=by
      rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hq]; simp
    have hb:=norm_inner_le_norm (𝕜:=ℂ) q (x-ξ • q)
    rw [H,hq,one_mul] at hb
    have htriangle:=norm_sub_norm_le ξ (Inner.inner ℂ q x)
    rw [hξ,norm_sub_rev] at htriangle
    linarith
  obtain ⟨γ,hγ,hγclose⟩:=subset_overlap_phase x Q hx.le hQ η hη (hinner.trans hqual)
  let ζ:=star γ*ξ
  have hζ:‖ζ‖=1:=by unfold ζ; rw [norm_mul,norm_star,hγ,hξ,one_mul]
  have hγstar:star γ*γ=1:=by rw [Complex.star_def,Complex.conj_mul',hγ]; norm_num
  have hh:Q-ζ • q=star γ • (γ • Q-ξ • q):=by
    rw [smul_sub,smul_smul,smul_smul,hγstar,one_smul]
  refine ⟨ζ,hζ,?_⟩
  rw [hh,norm_smul,norm_star,hγ,one_mul]
  have he:γ • Q-ξ • q=(γ • Q-x)+(x-ξ • q):=by abel
  rw [he]
  calc
    _≤‖γ • Q-x‖+‖x-ξ • q‖:=norm_add_le _ _
    _≤Real.sqrt (2*η)+η:=by rw [norm_sub_rev (γ • Q) x]; exact add_le_add hγclose hclose
    _=_:=add_comm _ _

end YangEvenCuts
