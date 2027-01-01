import YangEvenCuts.WickDegreeBand
import YangEvenCuts.WickOneBodyWeight

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

structure WickBoundedLetter (d J:ℕ) where
  degree : ℕ
  degree_le : degree ≤ 2*J
  coeff : Form (d+d) degree
  norm_le : ‖gradeEmbed coeff‖ ≤ 1

noncomputable def wickBoundedWord (b:ℝ) {J:ℕ} :
    List (WickBoundedLetter d J) → WickOp d
  | [] => 1
  | u::us => wickFock b (gradeEmbed u.coeff) * wickBoundedWord b us

theorem wickBoundedWord_support_upper (b:ℝ) {J:ℕ} (us:List (WickBoundedLetter d J))
    (n:ℕ) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ) :
    FockDegreeLE (n+2*J*us.length) (wickBoundedWord b us ξ) := by
  induction us with
  | nil => simpa [wickBoundedWord] using hξ
  | cons u us ih =>
    rw [wickBoundedWord,mul_apply_eq_comp]
    apply FockDegreeLE_mono _ _ (wickFock_support_upper b _ u.coeff _ ih)
    simp only [List.length_cons,Nat.mul_succ]
    have hu:=u.degree_le
    omega

theorem wickBoundedWord_support_lower (b:ℝ) {J:ℕ} (us:List (WickBoundedLetter d J))
    (n:ℕ) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeGE n ξ) :
    FockDegreeGE (n-2*J*us.length) (wickBoundedWord b us ξ) := by
  induction us with
  | nil => simpa [wickBoundedWord] using hξ
  | cons u us ih =>
    rw [wickBoundedWord,mul_apply_eq_comp]
    apply FockDegreeGE_mono _ _ (wickFock_support_lower b _ u.coeff _ ih)
    simp only [List.length_cons,Nat.mul_succ]
    have hu:=u.degree_le
    omega

theorem wickBoundedWord_weight (b:ℝ) {J q:ℕ} (us:List (WickBoundedLetter d J))
    (n:ℕ) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ)
    (hband:n+2*J*us.length≤2*q)
    (Q:WickOp d) (K:ℝ) (hK:1≤K)
    (hletter:∀ (u:WickBoundedLetter d J) (x:Reused.Fk (Fin d)),
       FockDegreeLE (2*q) x → ‖Q (wickFock b (gradeEmbed u.coeff) x)‖≤K*‖Q x‖) :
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
      _ ≤ K*‖Q (wickBoundedWord b us ξ)‖ := hletter u _ hs
      _ ≤ K*(K^us.length*‖Q ξ‖) := mul_le_mul_of_nonneg_left (ih hband') (by linarith)
      _ = _ := by ring

noncomputable def wickWordAverage (b:ℝ) {J:ℕ} {ι:Type*}
    (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter d J)) : WickOp d :=
  ∑ i∈I,c i • wickBoundedWord b (us i)

theorem wickWordAverage_support (b:ℝ) {J n l N:ℕ} {ι:Type*}
    (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter d J))
    (hl:∀ i∈I,(us i).length≤l)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE N ξ) (hξ':FockDegreeGE n ξ) :
    FockDegreeLE (N+2*J*l) (wickWordAverage b I c us ξ) ∧
    FockDegreeGE (n-2*J*l) (wickWordAverage b I c us ξ) := by
  rw [wickWordAverage,LinearMap.sum_apply]
  constructor
  · apply FockDegreeLE_sum
    intro i hi
    rw [LinearMap.smul_apply]
    apply FockDegreeLE_smul
    apply FockDegreeLE_mono _ _ (wickBoundedWord_support_upper b (us i) N ξ hξ)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hl i hi)) _
  · apply FockDegreeGE_sum
    intro i hi
    rw [LinearMap.smul_apply]
    apply FockDegreeGE_smul
    apply FockDegreeGE_mono _ _ (wickBoundedWord_support_lower b (us i) n ξ hξ')
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (hl i hi)) _

theorem wickWordAverage_weight (b:ℝ) {J q n l:ℕ} {ι:Type*}
    (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter d J))
    (hl:∀ i∈I,(us i).length≤l) (hc:∑ i∈I,‖c i‖≤1)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ) (hband:n+2*J*l≤2*q)
    (Q:WickOp d) (K:ℝ) (hK:1≤K)
    (hletter:∀ (u:WickBoundedLetter d J) (x:Reused.Fk (Fin d)),
       FockDegreeLE (2*q) x → ‖Q (wickFock b (gradeEmbed u.coeff) x)‖≤K*‖Q x‖) :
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
      exact (wickBoundedWord_weight b (us i) n ξ hξ hh Q K hK hletter).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (hl i hi)) (norm_nonneg _))
    _ = (∑ i∈I,‖c i‖)*(K^l*‖Q ξ‖) := by rw [Finset.sum_mul]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hc (show 0≤K^l*‖Q ξ‖ by positivity)

end
end YangEvenCuts
