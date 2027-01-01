import YangEvenCuts.WickPrecedingProduct

namespace YangEvenCuts
open scoped BigOperators
section
variable {n q j k L:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 800000

theorem wickPhysical_leading_product (b α S μ B:ℝ) (w₀:Form (2*n) 2)
    (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ q:ℝ)≤B) (hL:L≤2*wickJ q)
    (hk:k≤L) (hl:2≤L) (ξ:PlaneFock n)
    (hξ:WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests b α S μ w₀) ξ)
    (hprev:∀ y:PlaneFock n,WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ∀ a≤L,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ q) a*‖gradeEmbed w‖)
    (v:Form (2*n+2*n) k) (u:Form (2*n+2*n) 2) (hv:‖gradeEmbed v‖=1) (hu:‖gradeEmbed u‖=1) :
    ‖(wickFock b (gradeEmbed v)*wickFock b (gradeEmbed u)) ξ‖≤
      wickT B (wickJ q) k*(‖wickFock b (gradeEmbed u) ξ‖+wickT B (wickJ q) 2*wickDelta q) := by
  let J:=wickJ q
  have hJ:1≤J:=(wickStableNumeric hq hlarge).1
  have hB0:0<B:=by
    have hJp:0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
    linarith
  let V:=wickPrecedingLetter B hB hJ (hk.trans hL) v hv.le
  let U:=wickPrecedingLetter B hB hJ (hl.trans hL) u hu.le
  let A:=wickFock b (gradeEmbed V.coeff)
  let C:=wickFock b (gradeEmbed U.coeff)
  have hm:1≤wickM q:=Nat.le_floor (by
        have hq':1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
        exact Real.one_le_rpow hq' (by norm_num))
  have hh:=wickPhysical_continuation b α S μ w₀ hq hlarge hj hjJ hb hb' hd hα hα' hr ξ hξ
    (Finset.univ:Finset Unit) (fun _=>1) (fun _=>[U]) (by simp) [V]
    (by intro i hi; simp; omega)
    (by
      intro x hx y hy
      simp only [List.mem_singleton] at hx
      subst x
      exact wickPrecedingLetter_contract b B hB hJ (hk.trans hL) v hv.le y (hprev y hy k hk v))
  have hword:wickWordAverage b (Finset.univ:Finset Unit) (fun _=>1) (fun _=>[U]) ξ=C ξ:=by
    simp [wickWordAverage,wickBoundedWord,C]
  rw [hword] at hh
  change ‖(A*1) (C ξ)‖≤max ‖C ξ‖ (wickDelta q) at hh
  rw [mul_one] at hh
  have hmax:‖A (C ξ)‖≤‖C ξ‖+wickDelta q:=hh.trans (max_le (le_add_of_nonneg_right (by unfold wickDelta; positivity)) (le_add_of_nonneg_left (norm_nonneg _)))
  have hV:=wickPrecedingLetter_apply b B hB hJ (hk.trans hL) v hv.le
  have hU:=wickPrecedingLetter_apply b B hB hJ (hl.trans hL) u hu.le
  have hTk:0<wickT B J k:=wickT_pos hB0 hJ k
  have hT2:0<wickT B J 2:=wickT_pos hB0 hJ 2
  have hV':wickFock b (gradeEmbed v)=((wickT B J k:ℝ):ℂ) • A:=by
    unfold A V
    rw [hV,smul_smul,mul_inv_cancel₀ (by exact_mod_cast hTk.ne'),one_smul]
  have hU':wickFock b (gradeEmbed u)=((wickT B J 2:ℝ):ℂ) • C:=by
    unfold C U
    rw [hU,smul_smul,mul_inv_cancel₀ (by exact_mod_cast hT2.ne'),one_smul]
  rw [hV',hU',smul_mul_assoc,mul_smul_comm,smul_smul,LinearMap.smul_apply,norm_smul,norm_mul]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hTk,abs_of_pos hT2]
  rw [mul_apply_eq_comp]
  calc
    _ ≤ (wickT B J k*wickT B J 2)*(‖C ξ‖+wickDelta q):=by gcongr
    _ = _:=by rw [LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT2]; unfold J; ring

end
end YangEvenCuts
