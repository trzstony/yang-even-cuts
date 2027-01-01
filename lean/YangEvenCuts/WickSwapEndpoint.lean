import YangEvenCuts.WickSwapWeightBound

namespace YangEvenCuts
open scoped BigOperators
section
variable {d J a c:ℕ}
attribute [local irreducible] wickFock gradeEmbed wickPrecedingLetter wickSwapWord wickSwapWeight wickBoundedWord

set_option maxHeartbeats 800000 in
theorem wickPreceding_commutator (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (hc:c≤2*J) (he:Even a)
    (v:Form (d+d) a) (u:Form (d+d) c) (hv:‖gradeEmbed v‖≤1) (hu:‖gradeEmbed u‖≤1) :
    wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ ha v hv).coeff)*
    wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ hc u hu).coeff)-
    wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ hc u hu).coeff)*
    wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ ha v hv).coeff)=
      (∑ x:WickLossIndex d a c,wickSwapWeight b B J v u x • wickBoundedWord b (wickSwapWord B hB hJ ha hc v u x))-
      (∑ x:WickLossIndex d c a,wickSwapWeight b B J u v x • wickBoundedWord b (wickSwapWord B hB hJ hc ha u v x)) := by
  let A:=wickFock b (gradeEmbed v)
  let C:=wickFock b (gradeEmbed u)
  let t:ℂ:=((wickT B J a*wickT B J c:ℝ):ℂ)⁻¹
  have hscaled:wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ ha v hv).coeff)*
      wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ hc u hu).coeff)-
      wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ hc u hu).coeff)*
      wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ ha v hv).coeff)=t • (A*C-C*A):=by
    rw [wickPrecedingLetter_apply,wickPrecedingLetter_apply]
    unfold A C t
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.ofReal_mul,mul_inv,mul_comm (((wickT B J c:ℝ):ℂ)⁻¹),smul_sub]
  have hcomm:=wickCommutator_loss_sum b v u he
  change A*C-C*A=_ at hcomm
  rw [hscaled,hcomm,smul_sub,Finset.smul_sum,Finset.smul_sum]
  apply congrArg₂ (·-·)
  · apply Finset.sum_congr rfl
    intro x _
    exact wickSwapTerm_word b B hB hJ ha hc v u x
  · apply Finset.sum_congr rfl
    intro x _
    have hh:=wickSwapTerm_word b B hB hJ hc ha u v x
    unfold t
    rw [mul_comm (wickT B J c) (wickT B J a)] at hh
    exact hh

/-- The two commutator sums as a single finite weighted family of actual
two-letter words. Negative terms are absorbed in the complex weight. -/
noncomputable def wickCommWeight (b B:ℝ) (J:ℕ) (v:Form (d+d) a) (u:Form (d+d) c) :
    WickLossIndex d a c ⊕ WickLossIndex d c a→ℂ :=
  Sum.elim (wickSwapWeight b B J v u) (fun x=> -wickSwapWeight b B J u v x)

noncomputable def wickCommWord (B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (hc:c≤2*J) (v:Form (d+d) a) (u:Form (d+d) c) :
    WickLossIndex d a c ⊕ WickLossIndex d c a→List (WickBoundedLetter d J) :=
  Sum.elim (wickSwapWord B hB hJ ha hc v u) (wickSwapWord B hB hJ hc ha u v)

theorem wickPreceding_swap_expansion (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (hc:c≤2*J) (he:Even a)
    (v:Form (d+d) a) (u:Form (d+d) c) (hv:‖gradeEmbed v‖≤1) (hu:‖gradeEmbed u‖≤1) :
    wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ ha v hv).coeff)*
    wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ hc u hu).coeff)-
    wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ hc u hu).coeff)*
    wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ ha v hv).coeff)=
      ∑ x:WickLossIndex d a c ⊕ WickLossIndex d c a,
        wickCommWeight b B J v u x • wickBoundedWord b (wickCommWord B hB hJ ha hc v u x) := by
  rw [wickPreceding_commutator b B hB hJ ha hc he v u hv hu,Fintype.sum_sum_type]
  simp [wickCommWeight,wickCommWord,sub_eq_add_neg,←Finset.sum_neg_distrib]

theorem wickCommWord_length (B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (hc:c≤2*J) (v:Form (d+d) a) (u:Form (d+d) c)
    (x:WickLossIndex d a c ⊕ WickLossIndex d c a) :
    (wickCommWord B hB hJ ha hc v u x).length=2 := by cases x <;> simp only [wickCommWord,Sum.elim_inl,Sum.elim_inr,wickSwapWord_length]

theorem wickCommWord_degrees (B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (hc:c≤2*J) (v:Form (d+d) a) (u:Form (d+d) c)
    (x:WickLossIndex d a c ⊕ WickLossIndex d c a) :
    ∀ w∈wickCommWord B hB hJ ha hc v u x,w.degree<a∨w.degree<c := by
  cases x with
  | inl x=>exact wickSwapWord_degrees B hB hJ ha hc v u x
  | inr x=>intro w hw; exact (wickSwapWord_degrees B hB hJ hc ha u v x w hw).symm

theorem wickCommWeight_bound {q:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B:ℝ) (hB:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1)
    (ha:a≤2*wickJ q) (hc:c≤2*wickJ q) (he:Even a)
    (v:Form (d+d) a) (u:Form (d+d) c) (hv:‖gradeEmbed v‖≤1) (hu:‖gradeEmbed u‖≤1) :
    (∑ x:WickLossIndex d a c ⊕ WickLossIndex d c a,‖wickCommWeight b B (wickJ q) v u x‖)≤(q:ℝ)^(-(2/5:ℝ)) := by
  rw [Fintype.sum_sum_type]
  simp only [wickCommWeight,Sum.elim_inl,Sum.elim_inr,norm_neg]
  exact wickSwapWeight_pair_bound hq hlarge b B hB hb hb' ha hc he v u hv hu

end
end YangEvenCuts
