import YangEvenCuts.WickContinuationPhysical
import YangEvenCuts.WickResidualNormalize

namespace YangEvenCuts
open scoped BigOperators
section
variable {n q j k l L:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 800000

theorem wickPhysical_prev_product (b α S μ B:ℝ) (w₀:Form (2*n) 2)
    (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ q:ℝ)≤B) (hL:L≤2*wickJ q)
    (hk:k≤L) (hl:l≤L) (ξ:PlaneFock n)
    (hξ:WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests b α S μ w₀) ξ)
    (hprev:∀ y:PlaneFock n,WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ∀ a≤L,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ q) a*‖gradeEmbed w‖)
    (v:Form (2*n+2*n) k) (u:Form (2*n+2*n) l) :
    ‖(wickFock b (gradeEmbed v)*wickFock b (gradeEmbed u)) ξ‖≤
      wickT B (wickJ q) k*wickT B (wickJ q) l*‖gradeEmbed v‖*‖gradeEmbed u‖ := by
  let J:=wickJ q
  have hJ:1≤J:=(wickStableNumeric hq hlarge).1
  let V:=wickResidualLetter B hB hJ (hk.trans hL) v
  let U:=wickResidualLetter B hB hJ (hl.trans hL) u
  have hh:‖wickBoundedWord b [V,U] ξ‖≤1:=by
    apply wickPhysical_word_bound b α S μ w₀ hq hlarge hj hjJ hb hb' hd hα hα' hr ξ hξ
    · simp
      have hm:1≤wickM q:=Nat.le_floor (by
        have hq':1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
        exact Real.one_le_rpow hq' (by norm_num))
      omega
    · intro x hx y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · exact wickResidualLetter_contract b B hB hJ (hk.trans hL) v y (hprev y hy k hk)
      · exact wickResidualLetter_contract b B hB hJ (hl.trans hL) u y (hprev y hy l hl)
  have hV:=wickResidualLetter_apply b B hB hJ (hk.trans hL) v
  have hU:=wickResidualLetter_apply b B hB hJ (hl.trans hL) u
  rw [hV,hU,smul_mul_assoc,mul_smul_comm,smul_smul,LinearMap.smul_apply,norm_smul,norm_mul]
  have hT {a:ℕ}:0≤wickT B J a:=by
    have hB0:0<B:=by
      have hJp:0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
      linarith
    exact (wickT_pos hB0 hJ a).le
  simp only [Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (hT (a:=k)) (norm_nonneg _)),abs_of_nonneg (mul_nonneg (hT (a:=l)) (norm_nonneg _))]
  change (wickT B J k*‖gradeEmbed v‖)*(wickT B J l*‖gradeEmbed u‖)*‖(wickFock b (gradeEmbed V.coeff)*wickFock b (gradeEmbed U.coeff)) ξ‖≤_
  have hword:wickBoundedWord b [V,U] ξ=(wickFock b (gradeEmbed V.coeff)*wickFock b (gradeEmbed U.coeff)) ξ:=by
    simp [wickBoundedWord]
  rw [←hword]
  calc
    _ ≤ (wickT B J k*‖gradeEmbed v‖)*(wickT B J l*‖gradeEmbed u‖)*1:=mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_nonneg (hT (a:=k)) (norm_nonneg _)) (mul_nonneg (hT (a:=l)) (norm_nonneg _)))
    _ = _:=by unfold J; ring

end
end YangEvenCuts
