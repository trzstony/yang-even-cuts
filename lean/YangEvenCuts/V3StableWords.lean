import YangEvenCuts.V3LetterTests
import YangEvenCuts.WickStableWords
namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}
theorem v3BoundedWord_weight (b B:ℝ) {J q:ℕ} (us:List (WickBoundedLetter d J))
    (n:ℕ) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ)
    (hband:n+2*J*us.length≤2*q)
    (hnorm:∀ u∈us,V3Normalized B u)
    (Q:WickOp d) (K:ℝ) (hK:1≤K)
    (hletter:∀ (u:WickBoundedLetter d J) (x:Reused.Fk (Fin d)),
       V3Normalized B u → FockDegreeLE (2*q) x → ‖Q (wickFock b (gradeEmbed u.coeff) x)‖≤K*‖Q x‖) :
    ‖Q (wickBoundedWord b us ξ)‖≤K^us.length*‖Q ξ‖ := by
  induction us with
  | nil => simp [wickBoundedWord]
  | cons u us ih =>
    have hband':n+2*J*us.length≤2*q:=by
      simp only [List.length_cons,Nat.mul_succ] at hband
      omega
    have hs:=FockDegreeLE_mono _ hband' (wickBoundedWord_support_upper b us n ξ hξ)
    rw [wickBoundedWord,mul_apply_eq_comp,List.length_cons,pow_succ']
    calc
      _ ≤ K*‖Q (wickBoundedWord b us ξ)‖ := hletter u _ (hnorm u List.mem_cons_self) hs
      _ ≤ K*(K^us.length*‖Q ξ‖) := mul_le_mul_of_nonneg_left (ih hband' (fun w hw=>hnorm w (List.mem_cons_of_mem _ hw))) (by linarith)
      _ = _ := by ring

theorem v3WordAverage_weight (b B:ℝ) {J q n l:ℕ} {ι:Type*}
    (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter d J))
    (hl:∀ i∈I,(us i).length≤l) (hc:∑ i∈I,‖c i‖≤1)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ) (hband:n+2*J*l≤2*q)
    (hnorm:∀ i∈I,∀ u∈us i,V3Normalized B u)
    (Q:WickOp d) (K:ℝ) (hK:1≤K)
    (hletter:∀ (u:WickBoundedLetter d J) (x:Reused.Fk (Fin d)),
       V3Normalized B u → FockDegreeLE (2*q) x → ‖Q (wickFock b (gradeEmbed u.coeff) x)‖≤K*‖Q x‖) :
    ‖Q (wickWordAverage b I c us ξ)‖≤K^l*‖Q ξ‖ := by
  classical
  rw [wickWordAverage,LinearMap.sum_apply,map_sum]
  calc
    _ ≤ ∑ i∈I,‖Q ((c i • wickBoundedWord b (us i)) ξ)‖ := norm_sum_le _ _
    _ ≤ ∑ i∈I,‖c i‖*(K^l*‖Q ξ‖) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [LinearMap.smul_apply,map_smul,norm_smul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hh:n+2*J*(us i).length≤2*q:=
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hl i hi)) _).trans hband
      exact (v3BoundedWord_weight b B (us i) n ξ hξ hh (hnorm i hi) Q K hK hletter).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (hl i hi)) (norm_nonneg _))
    _ = (∑ i∈I,‖c i‖)*(K^l*‖Q ξ‖) := by rw [Finset.sum_mul]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hc (show 0≤K^l*‖Q ξ‖ by positivity)


end
end YangEvenCuts
