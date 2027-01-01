import YangEvenCuts.WickLeadingProduct
import YangEvenCuts.WickInverseMixedBound
import YangEvenCuts.WickInverseNumeric

namespace YangEvenCuts
open scoped BigOperators
section
variable {n q j k:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 800000

theorem wickPhysical_inverse_two (b α S μ B:ℝ) (w₀:Form (2*n) 2)
    (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ q:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hBupper:B≤3*(q:ℝ))
    (hk:2≤k) (hkJ:k≤2*wickJ q) (he:Even k)
    (ξ:PlaneFock n)
    (hξ:WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests b α S μ w₀) ξ)
    (hprev:∀ y:PlaneFock n,WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ∀ a≤k,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ q) a*‖gradeEmbed w‖)
    (v:Form (2*n+2*n) k) (u:Form (2*n+2*n) 2) (hv:‖gradeEmbed v‖=1) (hu:‖gradeEmbed u‖=1) :
    ‖wickFock b (wedgeFock (gradeEmbed v) (gradeEmbed u)) ξ‖≤
      wickT B (wickJ q) k*(‖wickFock b (gradeEmbed u) ξ‖+(q:ℝ)^(1/4:ℝ)) := by
  let J:=wickJ q
  have hJ:1≤J:=(wickStableNumeric hq hlarge).1
  have hB0:0<B:=by
    have hJp:0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
    linarith
  have hk' : 2≤2*J:=by omega
  have hprod:=wickPhysical_leading_product b α S μ B w₀ hq hlarge hj hjJ hb hb' hd hα hα' hr hB hkJ (le_refl k) hk ξ hξ hprev v u hv hu
  have hmix:=wickInverse_mixed_bound b B hb hb' hB0 hJ hkJ hk' ξ v u
    (fun a ha c hc x y=>wickPhysical_prev_product b α S μ B w₀ hq hlarge hj hjJ hb hb' hd hα hα' hr hB hkJ ha (hc.trans hk) ξ hξ hprev x y)
  rw [hv,hu,mul_one,mul_one, min_eq_right hk,LinearMap.sub_apply] at hmix
  have hnum:=wickInverse_two_numeric hq hlarge B hBq hBupper hk hkJ he
  have hT:0<wickT B J k:=wickT_pos hB0 hJ k
  have hnum':wickT B J 2*wickDelta q*wickT B J k+
    (∑ h∈Finset.Icc 1 2,(2*(J:ℝ))^h*wickT B J (k-h)*wickT B J (2-h))≤
    (q:ℝ)^(1/4:ℝ)*wickT B J k:=by
    exact (by
      have hh:=mul_le_mul_of_nonneg_right hnum hT.le
      rw [add_mul,div_mul_cancel₀ _ hT.ne'] at hh
      exact hh)
  let X:=wickFock b (wedgeFock (gradeEmbed v) (gradeEmbed u)) ξ
  let Y:=(wickFock b (gradeEmbed v)*wickFock b (gradeEmbed u)) ξ
  have htriangle:‖X‖≤‖Y‖+‖X-Y‖:=by
    calc
      _ = ‖Y+(X-Y)‖:=by rw [show Y+(X-Y)=X by abel]
      _ ≤ _:=norm_add_le _ _
  have H:=htriangle.trans (add_le_add hprod hmix)
  nlinarith only [H,hnum']

end
end YangEvenCuts
