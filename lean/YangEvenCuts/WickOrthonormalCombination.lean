import YangEvenCuts.WickContinuationPhysical
import YangEvenCuts.WickPreceding

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {d a J:ℕ}

theorem wickOrthonormalCombination_norm (v:ι→Form (d+d) a)
    (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i))) (z:ι→ℂ) :
    ‖gradeEmbed (∑ i,z i • v i)‖^2=∑ i,‖z i‖^2 := by
  have hE:gradeEmbed (∑ i,z i • v i)=∑ i,z i • gradeEmbed (v i):=by rw [gradeEmbed_sum]; simp_rw [gradeEmbed_smul]
  rw [hE]
  have horth:=orthonormal_iff_ite.mp hv
  have hh:Inner.inner ℂ (∑ i,z i • gradeEmbed (v i)) (∑ i,z i • gradeEmbed (v i))=
      ∑ i:ι,((‖z i‖^2:ℝ):ℂ) := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum,Finset.sum_eq_single i]
    · rw [inner_smul_left,inner_smul_right,horth,if_pos rfl,mul_one]
      simp [Complex.conj_mul',Complex.star_def,Complex.ofReal_pow]
    · intro j _ hij
      rw [inner_smul_left,inner_smul_right,horth,if_neg (Ne.symm hij),mul_zero,mul_zero]
    · simp
  have h:=congrArg Complex.re hh
  rw [inner_self_eq_norm_sq_to_K] at h
  simp [←Complex.ofReal_pow] at h
  exact h

theorem wickOrthonormalCombination_unit (v:ι→Form (d+d) a)
    (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i))) (z:ι→ℂ) (hz:∑ i,‖z i‖^2=1) :
    ‖gradeEmbed (∑ i,z i • v i)‖=1 := by
  have hh:=wickOrthonormalCombination_norm v hv z
  rw [hz] at hh
  nlinarith [norm_nonneg (gradeEmbed (∑ i,z i • v i))]

theorem wickOrthonormal_member_norm (v:ι→Form (d+d) a)
    (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i))) (i:ι) :
    ‖gradeEmbed (v i)‖≤1:= (hv.1 i).le

theorem wickPreceding_combination (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J) (ha:a≤2*J)
    (v:ι→Form (d+d) a) (hv:Orthonormal ℂ (fun i=>gradeEmbed (v i))) (z:ι→ℂ)
    (hz:∑ i,‖z i‖^2=1) :
    (∑ i,z i • wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ ha (v i) (wickOrthonormal_member_norm v hv i)).coeff))=
      wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ ha (∑ i,z i • v i) (wickOrthonormalCombination_unit v hv z hz).le).coeff) := by
  rw [wickPrecedingLetter_apply,gradeEmbed_sum]
  simp only [wickPrecedingLetter_apply,gradeEmbed_smul,map_sum,map_smul,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem wickBoundedWord_replicate (b:ℝ) (u:WickBoundedLetter d J) (s:ℕ) :
    wickBoundedWord b (List.replicate s u)=(wickFock b (gradeEmbed u.coeff))^s := by
  induction s with
  | zero=>simp [wickBoundedWord]
  | succ s ih=>rw [List.replicate_succ,wickBoundedWord,ih,pow_succ']

end
end YangEvenCuts
