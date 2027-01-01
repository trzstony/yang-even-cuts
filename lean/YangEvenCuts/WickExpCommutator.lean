import YangEvenCuts.WickOmega
import Mathlib.RingTheory.Nilpotent.Exp

namespace YangEvenCuts
open scoped BigOperators
section
variable {A:Type*} [Ring A] [Algebra ℂ A] [Module ℚ A] [IsScalarTower ℚ ℂ A]

theorem nilpotent_comm_pow (T B C:A) (h:T*B-B*T=C) (hc:Commute T C) (n:ℕ) :
    T^(n+1)*B-B*T^(n+1)=(n+1:ℕ) • (C*T^n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have he:T^(n+1)*B=B*T^(n+1)+(n+1:ℕ) • (C*T^n) := by
      exact by rw [←ih]; abel
    rw [pow_succ',mul_assoc,he,mul_add,mul_smul_comm,←mul_assoc T C,hc.eq,mul_assoc,
      ←pow_succ']
    have hb:T*B=B*T+C:=by rw [←h]; abel
    rw [←mul_assoc T B,hb,add_mul, mul_assoc B T,←pow_succ']
    rw [succ_nsmul]
    simp [add_nsmul,add_mul] <;> abel

theorem nilpotent_exp_comm (T B C:A) (h:T*B-B*T=C) (hc:Commute T C) (hn:IsNilpotent T) :
    IsNilpotent.exp T * B-B*IsNilpotent.exp T=C*IsNilpotent.exp T := by
  obtain ⟨N,hN⟩:=hn
  have hN':T^(N+1)=0:=by rw [pow_succ,hN,zero_mul]
  rw [IsNilpotent.exp_eq_sum hN']
  conv_rhs => rw [Finset.sum_range_succ,hN,smul_zero,add_zero]
  simp only [←Rat.cast_smul_eq_qsmul ℂ, Rat.cast_inv,Rat.cast_natCast,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,←Finset.sum_sub_distrib,←smul_sub]
  rw [Finset.sum_range_succ']
  simp only [pow_zero,one_mul,mul_one,sub_self,smul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro n hn
  rw [nilpotent_comm_pow T B C h hc n,←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  congr 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  <;> ring

theorem nilpotent_exp_commute (T B:A) (hc:Commute T B) (hn:IsNilpotent T) :
    Commute (IsNilpotent.exp T) B := by
  have h:=nilpotent_exp_comm T B 0 (sub_eq_zero.mpr hc.eq) (Commute.zero_right _) hn
  simpa [Commute,SemiconjBy,sub_eq_zero] using h

end
end YangEvenCuts
