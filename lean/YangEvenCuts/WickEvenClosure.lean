import YangEvenCuts.WickEvenFamilyBound
import YangEvenCuts.WickEvenReduce
import YangEvenCuts.WickEulerPairEndpoint

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n q j k:ℕ}
attribute [local irreducible] wickFock gradeEmbed wickPhysicalTests
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem wickT_even_square_step {B:ℝ} (hB:0<B) (J:ℕ) {j k:ℕ} (hj:1≤j) (hk:2+k=2*j) :
    (j:ℝ)*(wickT B J (2+k))^2=B*(wickT B J k)^2:=by
  have hk':k=2*(j-1):=by omega
  have hj':j-1+1=j:=by omega
  rw [hk,wickT_even,hk',wickT_even,←hj',wickEvenT_succ hB,mul_pow,Real.sq_sqrt (by positivity)]
  have hjr:((j-1+1:ℕ):ℝ)≠0:=by positivity
  field_simp
  rw [show (j-1)+1-1=j-1 by omega]

theorem wickEven_induction_physical (b B α S μ:ℝ) (w₀:Form (2*n) 2)
    (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hbd:b*((2*n):ℝ)=q) (hS:2*S=b*(1-b)*((2*n):ℝ))
    (hα:0<α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ q:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hBupper:B≤3*(q:ℝ)) (hBdef:B=2*S*wickTau q μ)
    (hk:2+k=2*j) (hS1:(q:ℝ)/4≤S) (hS2:S≤q/2) (hμ:0≤μ) (hμ2:μ≤2)
    (hD:4*(q:ℝ)^(1/14:ℝ)/α≤(q:ℝ)^(1/3:ℝ)/100) (hw:IsUnit w₀)
    (ξ:PlaneFock n) (hξ:WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests b α S μ w₀) ξ)
    (hprev:∀ y:PlaneFock n,WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ∀ a≤k,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ q) a*‖gradeEmbed w‖)
    (hcur:∀ a<2+k,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ q) a*‖gradeEmbed w‖)
    (u:Form (2*n+2*n) (2+k)) :
    ‖wickFock b (gradeEmbed u) ξ‖≤wickT B (wickJ q) (2+k)*‖gradeEmbed u‖ := by
  by_contra hn
  have hu:‖gradeEmbed u‖≠0:=by
    intro h
    have hz:=norm_eq_zero.mp h
    rw [hz,map_zero,LinearMap.zero_apply,norm_zero,norm_zero,mul_zero] at hn
    exact hn le_rfl
  obtain ⟨v,hv,hmax,hpeak⟩:=wickGrade_peak b ξ u hu
  let F:=‖wickFock b (gradeEmbed v) ξ‖
  let T:=wickT B (wickJ q) k
  have hF:wickT B (wickJ q) (2+k)<F:=by
    apply lt_of_not_ge
    intro h
    exact hn ((hmax u).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by positivity
    linarith
  have hJ:1≤wickJ q:=(wickStableNumeric hq hlarge).1
  have hFp:0<F:=(wickT_pos hB0 hJ _).trans hF
  have hTp:0<T:=wickT_pos hB0 hJ _
  have hFT:B*T^2<(j:ℝ)*F^2:=by
    rw [←wickT_even_square_step hB0 (wickJ q) (by omega : 1≤j) hk]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hF (wickT_pos hB0 hJ _).le (by norm_num)) (by exact_mod_cast (show 0<j by omega))
  have hkJ:k≤2*wickJ q:=by omega
  have hk0:2≤k:=by omega
  have he:Even k:=⟨j-1,by omega⟩
  have hopt:∀ z:Form (2*n+2*n) 2,‖gradeEmbed z‖=1→F*‖gradeEmbed (contraction (cutCoeff v) z)‖≤
      T*(‖wickFock b (gradeEmbed z) ξ‖+(q:ℝ)^(1/4:ℝ)):=by
    intro z hz
    exact wickPhysical_contraction_optimized b α S μ B w₀ hq hlarge hj hjJ hb hb' hd hα.le hα' hr hB hBq hBupper hk0 hkJ he ξ hξ hprev v z hz hFp hpeak
  have hfamily:=wickPhysical_even_family_bound b B α S μ w₀ hq hlarge hj hjJ hb hb' hd hα hα' hr hB hBq hkJ he hk hS1 hS2 hμ hμ2 hD hw ξ hξ hprev (hcur k (by omega)) v hv F hFp hFT hopt
  have hEuler:=wickEuler_endpoint_pairs hq hlarge b B S hB hBq hb hb' (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hbd) (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hS) (by linarith) (by omega : 2+k≤2*wickJ q) (⟨j,by omega⟩ : Even (2+k)) (wickPhysicalTests b α S μ w₀) ξ hξ v hv hcur hmax hF
  have hjcast:((2+k:ℕ):ℝ)/2=(j:ℝ):=by rw [hk]; push_cast; ring
  rw [hjcast] at hEuler
  have H:=hEuler.trans (mul_le_mul_of_nonneg_left (add_le_add_left hfamily _) (by positivity [show 0≤S by linarith] : 0≤2*S*(1+(q:ℝ)^(-(2/5:ℝ)))))
  rw [hBdef] at hFT
  exact wickEven_reduce_scalar hq hlarge hjJ (by omega) (by linarith) hTp hFp hμ hμ2 hFT H

end
end YangEvenCuts
