import YangEvenCuts.WickFamilyMoments

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem wickFamilyMoment_zero (g:ι→ℝ) : wickFamilyMoment g 0=1 := by
  unfold wickFamilyMoment wickMomentTerm
  rw [Fintype.sum_unique]
  simp [wickMultiplicity]

theorem wickFamilyMoment_nonneg (g:ι→ℝ) (hg:∀ i,0≤g i) (s:ℕ) :
    0≤wickFamilyMoment g s:=Finset.sum_nonneg (fun f _=>wickMomentTerm_nonneg g hg f)

theorem wickFamilyMoment_pow (g:ι→ℝ) (lam:ℝ) (hlam:0≤lam) (hg:∀ i,0≤g i)
    (hs:∑ i,g i=1) (hgLambda:∀ i,g i≤lam) (s:ℕ) :
    wickFamilyMoment g s≤(1+(s:ℝ)*lam)^s := by
  induction s with
  | zero => simp [wickFamilyMoment_zero]
  | succ s ih =>
    have h₀:0≤1+(s:ℝ)*lam:=by positivity
    have h₁:0≤1+((s+1:ℕ):ℝ)*lam:=by positivity
    have hle:1+(s:ℝ)*lam≤1+((s+1:ℕ):ℝ)*lam:=by push_cast; nlinarith
    calc
      _ ≤ (1+(s:ℝ)*lam)*wickFamilyMoment g s := wickFamilyMoment_rec g lam hg hs hgLambda s
      _ ≤ (1+(s:ℝ)*lam)*(1+(s:ℝ)*lam)^s:=mul_le_mul_of_nonneg_left ih h₀
      _ ≤ (1+((s+1:ℕ):ℝ)*lam)*(1+((s+1:ℕ):ℝ)*lam)^s:=
        mul_le_mul hle (pow_le_pow_left₀ h₀ hle _) (by positivity) h₁
      _ = _:=by rw [pow_succ']

theorem wickFamilyMoment_factorial (g:ι→ℝ) (lam:ℝ) (hlam:0≤lam) (hg:∀ i,0≤g i)
    (hs:∑ i,g i=1) (hgLambda:∀ i,g i≤lam) {s:ℕ} (hs0:0<s) :
    wickFamilyMoment g s/(s.factorial:ℝ)≤(Real.exp 1*(lam+1/(s:ℝ)))^s := by
  have hs':0<(s:ℝ):=by exact_mod_cast hs0
  have hf:0<(s.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos s
  have he: (1+(s:ℝ)*lam)^s/(s.factorial:ℝ)=
      ((s:ℝ)^s/(s.factorial:ℝ))*(lam+1/(s:ℝ))^s := by
    have h:1+(s:ℝ)*lam=(s:ℝ)*(lam+1/(s:ℝ)):=by field_simp; ring
    rw [h,mul_pow]; ring
  calc
    _ ≤ (1+(s:ℝ)*lam)^s/(s.factorial:ℝ):=div_le_div_of_nonneg_right (wickFamilyMoment_pow g lam hlam hg hs hgLambda s) hf.le
    _ = _ := he
    _ ≤ Real.exp (s:ℝ)*(lam+1/(s:ℝ))^s:=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (s:ℝ) hs'.le s) (by positivity)
    _ = _:=by rw [mul_pow,←Real.exp_nat_mul]; simp

end
end YangEvenCuts
