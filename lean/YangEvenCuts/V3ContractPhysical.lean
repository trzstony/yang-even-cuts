import YangEvenCuts.V3InverseTwoPhysical
import YangEvenCuts.WickContractPhysical

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n p q j k:ℕ}
attribute [local irreducible] wickFock gradeEmbed wedgeFock
set_option maxHeartbeats 1000000
theorem v3Physical_contraction_optimized (b α S μ B:ℝ) (w₀:Form (2*n) 2)
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ p)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n:ℕ):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ p:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hBupper:B≤3*(q:ℝ))
    (hk:2≤k) (hkJ:k≤2*wickJ p) (he:Even k)
    (ξ:PlaneFock n)
    (hξ:V3TestClass p q (wickJ p) (wickM p) j (wickPhysicalTests b α S μ w₀) ξ)
    (hprev:∀ y:PlaneFock n,V3TestClass p q (wickJ p) (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ∀ a≤k,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ p) a*‖gradeEmbed w‖)
    (v:Form (2*n+2*n) (2+k)) (z:Form (2*n+2*n) 2) (hz:‖gradeEmbed z‖=1)
    (hF:0<‖wickFock b (gradeEmbed v) ξ‖)
    (hpeak:∀ u:Form (2*n+2*n) (2+k),Inner.inner ℂ (wickFock b (gradeEmbed v) ξ) (wickFock b (gradeEmbed u) ξ)=
      ((‖wickFock b (gradeEmbed v) ξ‖^2:ℝ):ℂ)*Inner.inner ℂ (gradeEmbed v) (gradeEmbed u)) :
    ‖wickFock b (gradeEmbed v) ξ‖*‖gradeEmbed (contraction (cutCoeff v) z)‖≤
      wickT B (wickJ p) k*(‖wickFock b (gradeEmbed z) ξ‖+(Real.sqrt (q:ℝ)*(p:ℝ)^(-(1/4:ℝ)))) := by
  let M:=wickT B (wickJ p) k*(‖wickFock b (gradeEmbed z) ξ‖+(Real.sqrt (q:ℝ)*(p:ℝ)^(-(1/4:ℝ))))
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    linarith
  have hM:0≤M:=by unfold M; positivity [wickT_pos hB0 (wickStableNumeric hp hlarge).1 k]
  apply wickContract_optimize b ξ v z M hM hF hpeak
  intro u
  by_cases hu:‖gradeEmbed u‖=0
  · rw [norm_eq_zero.mp hu,wedgeFock_zero_left,map_zero,LinearMap.zero_apply,norm_zero,norm_zero,mul_zero]
  · let U:=wickUnitCoeff u
    have hU:‖gradeEmbed U‖=1:=by
      unfold U wickUnitCoeff
      rw [gradeEmbed_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hu]
    have hh:=v3Physical_inverse_two b α S μ B w₀ hp hpq hlarge hj hjJ hb hb' hd hα hα' hr hB hBq hBupper hk hkJ he ξ hξ hprev U z hU hz
    change ‖wickFock b (wedgeFock (gradeEmbed U) (gradeEmbed z)) ξ‖≤M at hh
    have hscale:gradeEmbed u=((‖gradeEmbed u‖:ℝ):ℂ) • gradeEmbed U:=(wickUnitCoeff_scale u).symm
    conv_lhs => rw [hscale,wedgeFock_smul_left,map_smul,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)


end
end YangEvenCuts
