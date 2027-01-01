import YangEvenCuts.WickInverseTwoPhysical
import YangEvenCuts.WickContractOptimize

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n q j k:ℕ}
attribute [local irreducible] wickFock gradeEmbed wedgeFock
set_option maxHeartbeats 1200000

theorem wickPhysical_contraction_optimized (b α S μ B:ℝ) (w₀:Form (2*n) 2)
    (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ q:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hBupper:B≤3*(q:ℝ))
    (hk:2≤k) (hkJ:k≤2*wickJ q) (he:Even k)
    (ξ:PlaneFock n)
    (hξ:WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests b α S μ w₀) ξ)
    (hprev:∀ y:PlaneFock n,WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ∀ a≤k,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ q) a*‖gradeEmbed w‖)
    (v:Form (2*n+2*n) (2+k)) (z:Form (2*n+2*n) 2) (hz:‖gradeEmbed z‖=1)
    (hF:0<‖wickFock b (gradeEmbed v) ξ‖)
    (hpeak:∀ u:Form (2*n+2*n) (2+k),Inner.inner ℂ (wickFock b (gradeEmbed v) ξ) (wickFock b (gradeEmbed u) ξ)=
      ((‖wickFock b (gradeEmbed v) ξ‖^2:ℝ):ℂ)*Inner.inner ℂ (gradeEmbed v) (gradeEmbed u)) :
    ‖wickFock b (gradeEmbed v) ξ‖*‖gradeEmbed (contraction (cutCoeff v) z)‖≤
      wickT B (wickJ q) k*(‖wickFock b (gradeEmbed z) ξ‖+(q:ℝ)^(1/4:ℝ)) := by
  let M:=wickT B (wickJ q) k*(‖wickFock b (gradeEmbed z) ξ‖+(q:ℝ)^(1/4:ℝ))
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by positivity
    linarith
  have hM:0≤M:=by unfold M; positivity [wickT_pos hB0 (wickStableNumeric hq hlarge).1 k]
  apply wickContract_optimize b ξ v z M hM hF hpeak
  intro u
  by_cases hu:‖gradeEmbed u‖=0
  · rw [norm_eq_zero.mp hu,wedgeFock_zero_left,map_zero,LinearMap.zero_apply,norm_zero,norm_zero,mul_zero]
  · let U:=wickUnitCoeff u
    have hU:‖gradeEmbed U‖=1:=by
      unfold U wickUnitCoeff
      rw [gradeEmbed_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hu]
    have hh:=wickPhysical_inverse_two b α S μ B w₀ hq hlarge hj hjJ hb hb' hd hα hα' hr hB hBq hBupper hk hkJ he ξ hξ hprev U z hU hz
    change ‖wickFock b (wedgeFock (gradeEmbed U) (gradeEmbed z)) ξ‖≤M at hh
    have hscale:gradeEmbed u=((‖gradeEmbed u‖:ℝ):ℂ) • gradeEmbed U:=(wickUnitCoeff_scale u).symm
    conv_lhs => rw [hscale,wedgeFock_smul_left,map_smul,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

end
end YangEvenCuts
