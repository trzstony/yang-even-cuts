import YangEvenCuts.WickEulerDiagonal
import YangEvenCuts.WickCommScale

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d a:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 1000000

theorem wickEuler_left_pairing (b:ℝ) (ξ:Reused.Fk (Fin d)) (v:Form (d+d) a)
    (hv:‖gradeEmbed v‖=1) :
    (Inner.inner ℂ (wickFock b (gradeEmbed v) ξ) (wickFock b (wickEulerSum b (gradeEmbed v)) ξ)).re+
      (Inner.inner ℂ (wickFock b (gradeEmbed v) ξ)
        (wickFock b ((a:ℂ) • gradeEmbed v-wickEulerSum b (gradeEmbed v)) ξ)).re=
      (a:ℝ)*‖wickFock b (gradeEmbed v) ξ‖^2 := by
  rw [←Complex.add_re,←inner_add_right]
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
  rw [show wickFock b (wickEulerSum b (gradeEmbed v)) ξ+
      ((a:ℂ) • wickFock b (gradeEmbed v) ξ-wickFock b (wickEulerSum b (gradeEmbed v)) ξ)=
      (a:ℂ) • wickFock b (gradeEmbed v) ξ by abel,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  simp only [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change (a:ℝ)*(‖wickFock b (gradeEmbed v) ξ‖*‖wickFock b (gradeEmbed v) ξ‖-0*0)=_
  ring

theorem wickEuler_adj_pairing (ξ:Reused.Fk (Fin d)) (A C:WickOp d) :
    (Inner.inner ℂ (A ξ) (C ξ)).re-(Inner.inner ℂ (star A ξ) (star C ξ)).re=
      (wickExpectation ξ (star A*C-C*star A)).re := by
  have h1:Inner.inner ℂ (A ξ) (C ξ)=wickExpectation ξ (star A*C):=by
    change _=Inner.inner ℂ ξ ((star A*C) ξ)
    rw [mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  have h2:Inner.inner ℂ (star C ξ) (star A ξ)=wickExpectation ξ (C*star A):=by
    change _=Inner.inner ℂ ξ ((C*star A) ξ)
    rw [mul_apply_eq_comp]
    have hh:=LinearMap.adjoint_inner_right (star C) ξ (star A ξ)
    rw [←LinearMap.star_eq_adjoint,star_star] at hh
    exact hh.symm
  have hc:(Inner.inner ℂ (star A ξ) (star C ξ)).re=(Inner.inner ℂ (star C ξ) (star A ξ)).re:=by
    rw [←inner_conj_symm (𝕜:=ℂ) (star A ξ) (star C ξ),Complex.conj_re]
  rw [h1,hc,h2,map_sub,Complex.sub_re]

theorem wickEuler_pairing_lower {q:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B:ℝ) (hB:(wickJ q:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1)
    (ha:a≤2*wickJ q) (he:Even a) (ξ:Reused.Fk (Fin d))
    (v:Form (d+d) a) (hv:‖gradeEmbed v‖=1)
    (hprev:∀ k<a,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ q) k*‖gradeEmbed w‖) :
    (a:ℝ)*(‖wickFock b (gradeEmbed v) ξ‖^2-(q:ℝ)^(-(2/5:ℝ))*(wickT B (wickJ q) a)^2)≤
      (Inner.inner ℂ (wickFock b (gradeEmbed v) ξ) (wickFock b (wickEulerSum b (gradeEmbed v)) ξ)).re+
      (Inner.inner ℂ (wickFock b (wickSharp (gradeEmbed v)) ξ) (wickFock b (wickEulerSum b (wickSharp (gradeEmbed v))) ξ)).re := by
  let u:Form (d+d) a:=(a:ℂ) • v-wickEulerForm b v
  have hu:gradeEmbed u=(a:ℂ) • gradeEmbed v-wickEulerSum b (gradeEmbed v):=by
    unfold u
    rw [sub_eq_add_neg,gradeEmbed_add,gradeEmbed_smul,show -(wickEulerForm b v)=(-1:ℂ) • wickEulerForm b v by simp,gradeEmbed_smul,wickEulerForm_embed,neg_one_smul,←sub_eq_add_neg]
  have hun:‖gradeEmbed u‖≤a:=by rw [hu]; exact (wickEulerForm_complement_norm b v hb hb').trans_eq (by rw [hv,mul_one])
  obtain ⟨w,hw⟩:=wickSharp_grade v
  have hwn:‖gradeEmbed w‖=1:=by rw [←hw,wickSharp_norm,hv]
  have hcomm:=wickComm_expect_scaled hq hlarge b B hB hBq hb hb' ha he ξ w u hprev
  rw [hwn,mul_one,←hw,wickSharp_map] at hcomm
  have hbound:‖wickExpectation ξ (star (wickFock b (gradeEmbed v))*wickFock b (gradeEmbed u)-wickFock b (gradeEmbed u)*star (wickFock b (gradeEmbed v)))‖≤(q:ℝ)^(-(2/5:ℝ))*(wickT B (wickJ q) a)^2*(a:ℝ):=
    hcomm.trans (mul_le_mul_of_nonneg_left hun (by positivity))
  have hp:=wickEuler_adj_pairing ξ (wickFock b (gradeEmbed v)) (wickFock b (gradeEmbed u))
  have hre:=Complex.re_le_norm (wickExpectation ξ (star (wickFock b (gradeEmbed v))*wickFock b (gradeEmbed u)-
      wickFock b (gradeEmbed u)*star (wickFock b (gradeEmbed v))))
  rw [←hp] at hre
  have hleft:=wickEuler_left_pairing b ξ v hv
  rw [wickEulerForm_complement,←hu,wickSharp_map,wickSharp_map]
  rw [←hu] at hleft
  linarith [hre.trans hbound]

end
end YangEvenCuts
