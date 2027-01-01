import YangEvenCuts.V3Continuation
import YangEvenCuts.WickContinuationNumeric

namespace YangEvenCuts
open scoped BigOperators
section
variable {n:ℕ}
attribute [local irreducible] wickFock gradeEmbed wickPhysicalTests

theorem v3Physical_continuation (b B α S μ:ℝ) (w₀:Form (2*n) 2) {p q j:ℕ}
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ p)
    (hB:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n:ℕ):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (ξ:PlaneFock n) (hξ:V3TestClass p q (wickJ p) (wickM p) j (wickPhysicalTests b α S μ w₀) ξ)
    {ι:Type*} (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter (2*n) (wickJ p)))
    (hc:∑ i∈I,‖c i‖≤1)
    (E:List (WickBoundedLetter (2*n) (wickJ p)))
    (hN:∀ i∈I,∀ u∈us i,V3Normalized B u)
    (hNE:∀ u∈E,V3Normalized B u)
    (hl:∀ i∈I,E.length+(us i).length≤3*wickM p)
    (hE:∀ u∈E,∀ y:PlaneFock n,V3TestClass p q (wickJ p) (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ‖wickFock b (gradeEmbed u.coeff) y‖≤1):
    ‖wickBoundedWord b E (wickWordAverage b I c us ξ)‖≤
      max ‖wickWordAverage b I c us ξ‖ (wickDelta p):=by
  obtain ⟨hJ,hJp,hwidth,hslack⟩:=wickStableNumeric hp hlarge
  have hband:q+wickClassWidth (wickJ p) (wickM p) j+2*wickJ p*(3*wickM p)≤2*q:=by
    rw [Nat.add_assoc,←wickClassWidth_step (by omega : 1≤j) hjJ]
    have :=hwidth (j-1)
    omega
  have hK:1≤v3CrudeK p (wickJ p):=v3CrudeK_ge_one _ _ (by omega)
  have hKδ:v3CrudeK p (wickJ p)*wickClassTheta p≤wickDelta p:=by
    apply le_trans _ (wickCrudeK_theta_le_delta hp hlarge)
    apply mul_le_mul_of_nonneg_right _ (by unfold wickClassTheta; positivity)
    unfold v3CrudeK wickCrudeK
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1≤p by omega)) (by omega)
  have hh:=v3Word_continuation_max b B (wickPhysicalTests b α S μ w₀) ξ hξ
    (fun I' c' us' hl' hc' hN' hn'=>v3PhysicalClass_stability b B α S μ w₀ hp hpq hlarge hj hjJ hB hb hb' hd hα hα' hr ξ hξ I' c' us' hl' hc' hN' hn')
    _ hK (fun u x hu hx=>v3CrudeK_letter b B hp hpq hlarge hB hb hb' hd u hu x hx)
    hband I c us hc E hN hNE hl hE
  exact hh.trans (max_le_max le_rfl hKδ)

theorem v3Physical_word_bound (b B α S μ:ℝ) (w₀:Form (2*n) 2) {p q j:ℕ}
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ p)
    (hB:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n:ℕ):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (ξ:PlaneFock n) (hξ:V3TestClass p q (wickJ p) (wickM p) j (wickPhysicalTests b α S μ w₀) ξ)
    (E:List (WickBoundedLetter (2*n) (wickJ p))) (hl:E.length≤3*wickM p)
    (hNE:∀ u∈E,V3Normalized B u)
    (hE:∀ u∈E,∀ y:PlaneFock n,V3TestClass p q (wickJ p) (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ‖wickFock b (gradeEmbed u.coeff) y‖≤1):
    ‖wickBoundedWord b E ξ‖≤1:=by
  have hh:=v3Physical_continuation b B α S μ w₀ hp hpq hlarge hj hjJ hB hb hb' hd hα hα' hr ξ hξ
      (Finset.univ:Finset Unit) (fun _=>1) (fun _=>[]) (by simp) E (by simp) hNE (by simp [hl]) hE
  have he:wickWordAverage b (Finset.univ:Finset Unit) (fun _=>1) (fun _=>[]:Unit→List (WickBoundedLetter (2*n) (wickJ p))) ξ=ξ:=by
    simp [wickWordAverage,wickBoundedWord]
  rw [he,hξ.1,max_eq_left (wickDelta_lt_one (by omega : 0<p)).le] at hh
  exact hh

end
end YangEvenCuts
