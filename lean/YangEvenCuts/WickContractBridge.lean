import YangEvenCuts.WickContractMap
import YangEvenCuts.WickContractPhysical
import YangEvenCuts.WickBaseEndpoint

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d k:ℕ}

theorem wickContractMap_unit_bound (v:Form (d+d) (2+k)) (z:HilbertForm (d+d) 2)
    (b:ℝ) (ξ:Reused.Fk (Fin d)) (F T R:ℝ)
    (h:∀ u:Form (d+d) 2,‖gradeEmbed u‖=1→F*‖gradeEmbed (contraction (cutCoeff v) u)‖≤
      T*(‖wickFock b (gradeEmbed u) ξ‖+R))
    (hz:‖z‖=1) :
    F*‖wickContractMap v (wickConj z)‖≤
      T*(‖wickFock b (gradeEmbed (WithLp.ofLp z)) ξ‖+R):=by
  have hh:=h (WithLp.ofLp z) (by rw [wickGrade_hilbert_norm,hz])
  rw [←wickContractMap_conj,wickGrade_hilbert_norm] at hh
  exact hh

theorem wickContractMap_perp_bound (v:Form (d+d) (2+k)) (z₁ z₂:HilbertForm (d+d) 2)
    (b:ℝ) (ξ:Reused.Fk (Fin d)) (F T R K:ℝ)
    (hF:0<F) (hT:0≤T) (hR:0≤R) (hK:0≤K)
    (h:∀ u:Form (d+d) 2,‖gradeEmbed u‖=1→F*‖gradeEmbed (contraction (cutCoeff v) u)‖≤
      T*(‖wickFock b (gradeEmbed u) ξ‖+R))
    (hperp:∀ u:HilbertForm (d+d) 2,‖u‖=1→Inner.inner ℂ z₁ u=0→Inner.inner ℂ z₂ u=0→
      ‖wickFock b (gradeEmbed (WithLp.ofLp u)) ξ‖≤K)
    (x:HilbertForm (d+d) 2) (hx1:Inner.inner ℂ (wickConj z₁) x=0) (hx2:Inner.inner ℂ (wickConj z₂) x=0) :
    ‖wickContractMap v x‖≤(T*(K+R)/F)*‖x‖ := by
  by_cases hx:x=0
  · simp [hx]
  let N:=‖x‖
  have hN:0<N:=norm_pos_iff.mpr hx
  let y:HilbertForm (d+d) 2:=((N:ℂ)⁻¹) • x
  let u:=wickConj y
  have hyn:‖y‖=1:=by
    unfold y
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN,inv_mul_cancel₀ hN.ne']
  have hun:‖u‖=1:=by rw [wickConj_norm,hyn]
  have hy1:Inner.inner ℂ (wickConj z₁) y=0:=by simp [y,inner_smul_right,hx1]
  have hy2:Inner.inner ℂ (wickConj z₂) y=0:=by simp [y,inner_smul_right,hx2]
  have hu1:Inner.inner ℂ z₁ u=0:=by
    unfold u
    rw [←wickConj_involutive z₁,wickConj_inner,hy1,star_zero]
  have hu2:Inner.inner ℂ z₂ u=0:=by
    unfold u
    rw [←wickConj_involutive z₂,wickConj_inner,hy2,star_zero]
  have hh:=wickContractMap_unit_bound v u b ξ F T R h hun
  rw [wickConj_involutive] at hh
  have hh':F*‖wickContractMap v y‖≤T*(K+R):=hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left (hperp u hun hu1 hu2) _) hT)
  have hybound:‖wickContractMap v y‖≤T*(K+R)/F:=(le_div_iff₀ hF).mpr (by simpa [mul_comm] using hh')
  have hscale:x=(N:ℂ) • y:=by
    unfold y
    rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hN.ne'),one_smul]
  conv_lhs=>rw [hscale,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]
  rw [mul_comm _ N]
  exact mul_le_mul_of_nonneg_left hybound hN.le

end
end YangEvenCuts
