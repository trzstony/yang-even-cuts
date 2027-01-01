import YangEvenCuts.WickDifferential

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickComm_right_commute (B:WickOp d) :
    Commute (wickCommLinear B) (LinearMap.mulRight ℂ B) := by
  apply LinearMap.ext
  intro X
  change wickComm B (X*B)=wickComm B X*B
  unfold wickComm
  rw [sub_mul,mul_assoc,mul_assoc]

theorem wickComm_add_right (B:WickOp d) :
    wickCommLinear B+LinearMap.mulRight ℂ B=LinearMap.mulLeft ℂ B := by
  apply LinearMap.ext
  intro X
  change wickComm B X+X*B=B*X
  simp [wickComm]

theorem wickMulLeft_pow (B X:WickOp d) (h:ℕ) :
    ((LinearMap.mulLeft ℂ B)^h) X=B^h*X := by
  induction h with
  | zero=>simp
  | succ h ih =>
    rw [pow_succ',mul_apply_eq_comp,ih]
    change B*(B^h*X)=B^(h+1)*X
    rw [←mul_assoc,pow_succ']

theorem wickMulRight_pow (B X:WickOp d) (h:ℕ) :
    ((LinearMap.mulRight ℂ B)^h) X=X*B^h := by
  induction h with
  | zero=>simp
  | succ h ih =>
    rw [pow_succ',mul_apply_eq_comp,ih]
    change X*B^h*B=X*B^(h+1)
    rw [mul_assoc,pow_succ]

theorem wickComm_binomial (B X:WickOp d) (h:ℕ) :
    B^h*X=∑ l∈Finset.range (h+1),(h.choose l:ℂ) •
      ((((wickCommLinear B)^l) X)*B^(h-l)) := by
  rw [←wickMulLeft_pow,←wickComm_add_right,(wickComm_right_commute B).add_pow,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  -- move commuting powers to put the right multiplication last
  rw [show (↑(h.choose l):WickOp d→ₗ[ℂ] WickOp d) = ((h.choose l:ℂ) • (1:WickOp d→ₗ[ℂ] WickOp d)) by
    rw [Nat.cast_smul_eq_nsmul,nsmul_one],mul_smul_comm,mul_one,LinearMap.smul_apply]
  rw [((wickComm_right_commute B).pow_pow l (h-l)).eq,mul_apply_eq_comp,wickMulRight_pow]

end
end YangEvenCuts
