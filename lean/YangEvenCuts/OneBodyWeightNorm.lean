import YangEvenCuts.OneBodyGradeWeight
import Mathlib.Analysis.SpecialFunctions.Exp

namespace YangEvenCuts
open scoped BigOperators

noncomputable def tiltNormSq {d k:ℕ} (θ:Fin d→ℝ) (x:HilbertForm d k) : ℝ :=
  ‖gradeWeightedHilbert (fun i=>Real.exp (θ i)) x‖^2

theorem fockWeight_exp {d:ℕ} (θ:Fin d→ℝ) (S:Finset (Fin d)) :
    fockWeight (fun i=>Real.exp (θ i)) S=(Real.exp (∑ i∈S,θ i):ℂ) := by
  unfold fockWeight
  rw [Real.exp_sum,Complex.ofReal_prod]

theorem tiltNormSq_formula {d k:ℕ} (θ:Fin d→ℝ) (x:HilbertForm d k) :
    tiltNormSq θ x=∑ I:DetIndex d k,Real.exp (2*(∑ i∈I.val,θ i))*‖x I‖^2 := by
  unfold tiltNormSq
  rw [gradeWeightedHilbert_norm]
  apply Finset.sum_congr rfl
  intro I hI
  rw [fockWeight_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_nat_mul]
  norm_num

theorem tiltNormSq_compare {d k:ℕ} (θ η:Fin d→ℝ) (x:HilbertForm d k) :
    tiltNormSq θ x≤Real.exp (2*(∑ i:Fin d,max (θ i-η i) 0))*tiltNormSq η x := by
  rw [tiltNormSq_formula,tiltNormSq_formula,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro I hI
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (sq_nonneg _)
  have h₁ : (∑ i∈I.val,(θ i-η i))≤∑ i∈I.val,max (θ i-η i) 0 :=
    Finset.sum_le_sum (fun i _=>le_max_left _ _)
  have h₂ : (∑ i∈I.val,max (θ i-η i) 0)≤∑ i:Fin d,max (θ i-η i) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>le_max_right _ _)
  rw [Finset.sum_sub_distrib] at h₁
  linarith

theorem tiltNormSq_continuous {d k:ℕ} (x:HilbertForm d k) : Continuous (fun θ:Fin d→ℝ=>tiltNormSq θ x) := by
  have h : (fun θ:Fin d→ℝ=>tiltNormSq θ x)=fun θ=>∑ I:DetIndex d k,Real.exp (2*(∑ i∈I.val,θ i))*‖x I‖^2 :=
    funext (fun θ=>tiltNormSq_formula θ x)
  rw [h]
  apply continuous_finsetSum
  intro I hI
  apply Continuous.mul _ continuous_const
  apply Real.continuous_exp.comp
  apply Continuous.mul continuous_const
  exact continuous_finsetSum _ (fun i _=>continuous_apply i)

theorem gradeWeighted_exp_scale {d k:ℕ} (A:ℝ) (θ:Fin d→ℝ) (x:HilbertForm d k) :
    ‖gradeWeightedHilbert (fun i=>A*Real.exp (θ i)) x‖^2=A^(2*k)*tiltNormSq θ x := by
  rw [gradeWeightedHilbert_norm,tiltNormSq_formula,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [fockWeight_mul,fockWeight_const,I.property,norm_mul,mul_pow,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,← pow_mul,fockWeight_exp,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_nat_mul]
  have he:|A|^(k*2)=A^(2*k):=by rw [Nat.mul_comm k 2,pow_mul,sq_abs,← pow_mul]
  rw [he]
  ring

end YangEvenCuts
