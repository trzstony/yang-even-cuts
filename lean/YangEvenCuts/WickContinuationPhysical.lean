import YangEvenCuts.WickContinuationNumeric

namespace YangEvenCuts
open scoped BigOperators
section
variable {n:ℕ}
attribute [local irreducible] wickFock gradeEmbed wickPhysicalTests

theorem wickCrudeK_letter (b:ℝ) {q J:ℕ} (hq:2≤q) (hJq:2*J≤q) (hb:0≤b)
    (hd:b^2*((2*n):ℝ)≤q) (u:WickBoundedLetter (2*n) J) (x:PlaneFock n)
    (hx:FockDegreeLE (2*q) x) :
    ‖wickFock b (gradeEmbed u.coeff) x‖≤wickCrudeK q J*‖x‖ := by
  have ha:u.degree≤q:=u.degree_le.trans hJq
  have hd':b^2*((2*n:ℕ):ℝ)≤q:=by push_cast; exact hd
  have hh:=wickFock_crude_bound b hq ha hb hd' u.coeff x hx
  apply hh.trans
  unfold wickCrudeK
  have he:6*u.degree≤12*J:=by have :=u.degree_le; omega
  have hq1:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  calc
    _ ≤ (q:ℝ)^(6*u.degree)*1*‖x‖:=by gcongr; exact u.norm_le
    _ ≤ _:=by rw [mul_one]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 he) (norm_nonneg _)

theorem wickPhysical_continuation (b α S μ:ℝ) (w₀:Form (2*n) 2) {q j:ℕ}
    (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (ξ:PlaneFock n)
    (hξ:WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests b α S μ w₀) ξ)
    {ι:Type*} (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter (2*n) (wickJ q)))
    (hc:∑ i∈I,‖c i‖≤1)
    (E:List (WickBoundedLetter (2*n) (wickJ q)))
    (hl:∀ i∈I,E.length+(us i).length≤3*wickM q)
    (hE:∀ u∈E,∀ y:PlaneFock n,
      WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y →
      ‖wickFock b (gradeEmbed u.coeff) y‖≤1) :
    ‖wickBoundedWord b E (wickWordAverage b I c us ξ)‖≤
      max ‖wickWordAverage b I c us ξ‖ (wickDelta q) := by
  obtain ⟨hJ,hJq,hwidth,hslack⟩:=wickStableNumeric hq hlarge
  have hband:q+wickClassWidth (wickJ q) (wickM q) j+2*wickJ q*(3*wickM q)≤2*q:=by
    rw [Nat.add_assoc,←wickClassWidth_step (by omega : 1≤j) hjJ]
    have :=hwidth (j-1)
    omega
  have hh:=wickWord_continuation_max b (wickPhysicalTests b α S μ w₀) ξ hξ
    (fun I' c' us' hl' hc' hn' => wickPhysicalClass_stability b α S μ w₀ hq hlarge hj hjJ hb hb' hd hα hα' hr ξ hξ I' c' us' hl' hc' hn')
    (wickCrudeK q (wickJ q)) (wickCrudeK_ge_one q _ (by omega))
    (wickCrudeK_letter b hq hJq hb hd) hband I c us hc E hl hE
  exact hh.trans (max_le_max le_rfl (wickCrudeK_theta_le_delta hq hlarge))

theorem wickPhysical_word_bound (b α S μ:ℝ) (w₀:Form (2*n) 2) {q j:ℕ}
    (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (ξ:PlaneFock n)
    (hξ:WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests b α S μ w₀) ξ)
    (E:List (WickBoundedLetter (2*n) (wickJ q))) (hl:E.length≤3*wickM q)
    (hE:∀ u∈E,∀ y:PlaneFock n,
      WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y →
      ‖wickFock b (gradeEmbed u.coeff) y‖≤1) :
    ‖wickBoundedWord b E ξ‖≤1 := by
  have hh:=wickPhysical_continuation b α S μ w₀ hq hlarge hj hjJ hb hb' hd hα hα' hr ξ hξ
      (Finset.univ:Finset Unit) (fun _=>1) (fun _=>[]) (by simp) E (by simp [hl]) hE
  have he:wickWordAverage b (Finset.univ:Finset Unit) (fun _=>1) (fun _=>[]:Unit→List (WickBoundedLetter (2*n) (wickJ q))) ξ=ξ:=by
    simp [wickWordAverage,wickBoundedWord]
  rw [he,hξ.1,max_eq_left (wickDelta_lt_one (by omega : 0<q)).le] at hh
  exact hh

end
end YangEvenCuts
