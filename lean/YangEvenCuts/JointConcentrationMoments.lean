import YangEvenCuts.ConcentrationMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-! The single probability measure in the Hessian argument is the mixture
of the three normalized slot spectral measures, with equal weights. -/
namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι]

noncomputable def jointWeights (p:Fin 3→ι→ℝ) (i:Fin 3×ι) : ℝ := p i.1 i.2/3
noncomputable def jointCenter (p d:Fin 3→ι→ℝ) : ℝ := (∑ j,∑ i,p j i*d j i)/3
noncomputable def jointRate (p d:Fin 3→ι→ℝ) (i:Fin 3×ι) : ℝ := d i.1 i.2-jointCenter p d

theorem jointWeights_sum (p:Fin 3→ι→ℝ) (hn:∀ j,∑ i,p j i=1) :
    ∑ i,jointWeights p i=1 := by
  rw [Fintype.sum_prod_type]
  simp only [jointWeights,← Finset.sum_div,hn]
  norm_num

theorem jointRate_centered (p d:Fin 3→ι→ℝ) (hn:∀ j,∑ i,p j i=1) :
    ∑ i,jointWeights p i*jointRate p d i=0 := by
  rw [Fintype.sum_prod_type]
  simp only [jointWeights,jointRate]
  have h (j:Fin 3) : (∑ i,p j i/3*(d j i-jointCenter p d)) =
      ((∑ i,p j i*d j i)-jointCenter p d)/3 := by
    simp_rw [div_mul_eq_mul_div,mul_sub,← Finset.sum_div,Finset.sum_sub_distrib,
      ← Finset.sum_mul,hn,one_mul]
  simp_rw [h,← Finset.sum_div,Finset.sum_sub_distrib]
  simp [jointCenter]
  ring

theorem joint_expMoment (p d:Fin 3→ι→ℝ) (u:ℝ) :
    expMoment (jointWeights p) (jointRate p d) u =
      Real.exp (-u*jointCenter p d) * (∑ j,expMoment (p j) (d j) u)/3 := by
  unfold expMoment
  rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold jointWeights jointRate
  rw [mul_sub,sub_eq_add_neg,Real.exp_add,neg_mul]
  ring

theorem joint_absolute_exp (p d:Fin 3→ι→ℝ) (hp:∀ j i,0≤p j i)
    (hn:∀ j,∑ i,p j i=1) (u:ℝ) (hu:0<u)
    (h:(∑ j, expMoment (p j) (d j) u)/3 *
       ((∑ j, expMoment (p j) (d j) (-u))/3)≤4) (j:Fin 3) :
    ∑ i,p j i*Real.exp (u*|d j i-jointCenter p d|)≤24 := by
  have he : expMoment (jointWeights p) (jointRate p d) u *
      expMoment (jointWeights p) (jointRate p d) (-u)≤4 := by
    rw [joint_expMoment,joint_expMoment]
    have hh : Real.exp (-u*jointCenter p d)*Real.exp (-(-u)*jointCenter p d)=1 := by
      rw [← Real.exp_add,show -u*jointCenter p d + -(-u)*jointCenter p d=0 by ring,Real.exp_zero]
    calc
      _ = (Real.exp (-u*jointCenter p d)*Real.exp (-(-u)*jointCenter p d)) *
        ((∑ j, expMoment (p j) (d j) u)/3 *
        ((∑ j, expMoment (p j) (d j) (-u))/3)) := by ring
      _ ≤ _ := by rw [hh,one_mul]; exact h
  have ha := absolute_exp_of_product (jointWeights p) (jointRate p d)
    (fun i => div_nonneg (hp _ _) (by norm_num)) (jointWeights_sum p hn)
    (jointRate_centered p d hn) u hu.le he
  rw [Fintype.sum_prod_type] at ha
  simp only [jointWeights,jointRate,div_mul_eq_mul_div,← Finset.sum_div] at ha
  have hb := Finset.single_le_sum (s:=Finset.univ) (f:=fun j =>
      ∑ i,p j i*Real.exp (u*|d j i-jointCenter p d|))
    (fun j _ => Finset.sum_nonneg fun i _ => mul_nonneg (hp _ _) (Real.exp_pos _).le)
    (Finset.mem_univ j)
  linarith

theorem joint_second_fourth (p d:Fin 3→ι→ℝ) (hp:∀ j i,0≤p j i)
    (hn:∀ j,∑ i,p j i=1) (u:ℝ) (hu:0<u)
    (h:(∑ j, expMoment (p j) (d j) u)/3 *
       ((∑ j, expMoment (p j) (d j) (-u))/3)≤4) (j:Fin 3) :
    (∑ i,p j i*(d j i-jointCenter p d)^2)≤48/u^2 ∧
      (∑ i,p j i*(d j i-jointCenter p d)^4)≤576/u^4 := by
  have ha := joint_absolute_exp p d hp hn u hu h j
  have h2 := polynomial_moment_of_absolute_exp (p j) (fun i => d j i-jointCenter p d) (hp j) u 24 hu ha 2
  have h4 := polynomial_moment_of_absolute_exp (p j) (fun i => d j i-jointCenter p d) (hp j) u 24 hu ha 4
  have hfour (r:ℝ) : |r|^4=r^4 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,pow_mul,sq_abs]
  simp only [sq_abs] at h2
  simp only [hfour] at h4
  norm_num [Nat.factorial] at h2 h4
  exact ⟨h2,h4⟩
end
end YangEvenCuts
