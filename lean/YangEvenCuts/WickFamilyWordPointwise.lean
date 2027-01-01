import YangEvenCuts.WickOrthonormalCombination

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {n a:ℕ}

theorem wickPhysical_combined_power_bound (b B α S μ:ℝ) (w₀:Form (2*n) 2) {q j:ℕ}
    (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ q:ℝ)≤B) (ha:a≤2*wickJ q)
    (ξ:PlaneFock n)
    (hξ:WickTestClass q (wickJ q) (wickM q) j (wickPhysicalTests b α S μ w₀) ξ)
    (v:ι→Form (2*n+2*n) a) (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i)))
    (hprev:∀ y:PlaneFock n,
      WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y →
      ∀ u:Form (2*n+2*n) a,‖wickFock b (gradeEmbed u) y‖≤wickT B (wickJ q) a*‖gradeEmbed u‖)
    {s:ℕ} (hs:s≤3*wickM q) (z:ι→ℂ) (hz:∑ i,‖z i‖^2=1) :
    ‖((∑ i,z i • wickFock b (gradeEmbed (wickPrecedingLetter B hB (wickStableNumeric hq hlarge).1 ha (v i) (wickOrthonormal_member_norm v hv i)).coeff))^s) ξ‖≤1 := by
  let hJ:1≤wickJ q:=(wickStableNumeric hq hlarge).1
  let w:=∑ i,z i • v i
  let u:=wickPrecedingLetter B hB hJ ha w (wickOrthonormalCombination_unit v hv z hz).le
  have hh:∀ y:PlaneFock n,WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y→
    ‖wickFock b (gradeEmbed u.coeff) y‖≤1:=by
    intro y hy
    exact wickPrecedingLetter_contract b B hB hJ ha w _ y (hprev y hy w)
  have hmem:∀ u'∈List.replicate s u,∀ y:PlaneFock n,
      WickTestClass q (wickJ q) (wickM q) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ‖wickFock b (gradeEmbed u'.coeff) y‖≤1:=by
    intro u' hu'
    have he:u'=u:=(List.mem_replicate.mp hu').2
    subst u'; exact hh
  have hword:=wickPhysical_word_bound b α S μ w₀ hq hlarge hj hjJ hb hb' hd hα hα' hr ξ hξ
    (List.replicate s u) (by simpa using hs) hmem
  rw [wickBoundedWord_replicate] at hword
  rw [wickPreceding_combination b B hB hJ ha v hv z hz]
  exact hword

end
end YangEvenCuts
