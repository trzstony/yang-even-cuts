import YangEvenCuts.WickMarkedSortedNumeric
import YangEvenCuts.WickMarkedTelescoping

namespace YangEvenCuts

noncomputable def wickMarkedBudget (m:ℕ) (β:ℝ) (s:ℕ) : ℝ :=
  (2:ℝ)^m*β^s

theorem wickMarkedBudget_pos (m s:ℕ) {β:ℝ} (hβ:0<β) :
    0<wickMarkedBudget m β s:=by unfold wickMarkedBudget; positivity

theorem wickMarkedBudget_drop (m s:ℕ) {β:ℝ} (hβ:0<β) (hs:0<s) :
    max (wickMarkedBudget m β (s-1)) (wickMarkedBudget m β (s-2))≤
      wickMarkedBudget m β s*max β⁻¹ ((β⁻¹)^2) := by
  have hB:=wickMarkedBudget_pos m s hβ
  apply max_le
  · have he:wickMarkedBudget m β (s-1)=wickMarkedBudget m β s*β⁻¹:=by
      unfold wickMarkedBudget
      conv_rhs => rw [show s=(s-1)+1 by omega,pow_succ]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hB.le
  · by_cases h:s=1
    · have he:wickMarkedBudget m β (s-2)=wickMarkedBudget m β s*β⁻¹:=by
        subst s; unfold wickMarkedBudget; norm_num; field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hB.le
    · have he:wickMarkedBudget m β (s-2)=wickMarkedBudget m β s*(β⁻¹)^2:=by
        unfold wickMarkedBudget
        have hs2:s-2+2=s:=by omega
        conv_rhs=>rw [←hs2,pow_add]
        field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hB.le

theorem wickMarkedBudget_telescope_slack {q:ℕ} (hq:2≤q) (hbig:600002≤(q:ℝ)^(1/1000:ℝ))
    {lam:ℝ} (hl:0≤lam) {s L:ℕ} (hs:0<s) (hL:L≤2*wickM q) :
    (L:ℝ)^2*((q:ℝ)^(-(2/5:ℝ))*
      max (wickMarkedBudget (wickM q) (wickFamilyBeta (wickM q) lam) (s-1))
          (wickMarkedBudget (wickM q) (wickFamilyBeta (wickM q) lam) (s-2)))
    ≤wickMarkedBudget (wickM q) (wickFamilyBeta (wickM q) lam) s/4 := by
  let m:=wickM q
  let β:=wickFamilyBeta m lam
  let C:=wickMarkedBudget m β s
  have hm:32≤m:=(wickMarked_m_range hq hbig).1
  have hβ:0<β:=wickFamilyBeta_pos (by omega) hl
  have hC:0<C:=wickMarkedBudget_pos m s hβ
  have hdrop:=wickMarkedBudget_drop m s hβ hs
  have hB1:=wickMarkedBudget_pos m (s-1) hβ
  have hB2:=wickMarkedBudget_pos m (s-2) hβ
  have hL':(L:ℝ)≤2*(m:ℝ):=by exact_mod_cast hL
  have hq0:0≤(q:ℝ):=by positivity
  change (L:ℝ)^2*((q:ℝ)^(-(2/5:ℝ))*max (wickMarkedBudget m β (s-1)) (wickMarkedBudget m β (s-2)))≤C/4
  calc
    _ ≤ (2*(m:ℝ))^2*((q:ℝ)^(-(2/5:ℝ))*(C*max β⁻¹ ((β⁻¹)^2))):=by gcongr
    _ = C*(4*(m:ℝ)^2*(q:ℝ)^(-(2/5:ℝ))*max β⁻¹ ((β⁻¹)^2)):=by ring
    _ ≤ C*(1/4:ℝ):=mul_le_mul_of_nonneg_left (wickMarked_swap_slack hq hbig hl) hC.le
    _ = _:=by ring

theorem wickMarkedBudget_sorted_slack {q:ℕ} (hq:2≤q) (hbig:600002≤(q:ℝ)^(1/1000:ℝ))
    {lam:ℝ} (hl:0≤lam) {s:ℕ} (hs:0<s) (hsm:s≤wickM q) :
    (Real.exp 1*(lam+1/(s:ℝ)))^s+wickDelta q≤
      wickMarkedBudget (wickM q) (wickFamilyBeta (wickM q) lam) s/2 := by
  let m:=wickM q
  let β:=wickFamilyBeta m lam
  have hm:32≤m:=(wickMarked_m_range hq hbig).1
  have hβ:0<β:=wickFamilyBeta_pos (by omega) hl
  have hβi:β⁻¹≤(m:ℝ):=wickFamilyBeta_inv (by omega) hl
  have hm1:1≤(m:ℝ):=by exact_mod_cast (show 1≤m by omega)
  have hδ:0≤wickDelta q:=Real.exp_nonneg _
  have h1:=wickMarked_sort_moment hm hs hsm hl
  have h2:wickDelta q≤wickMarkedBudget m β s/4:=by
    have he:wickDelta q*(β⁻¹)^s≤1/4:=by
      calc
        _ ≤ wickDelta q*(m:ℝ)^s:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hβ.le) hβi _) hδ
        _ ≤ wickDelta q*(m:ℝ)^m:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 hsm) hδ
        _ ≤ _:=wickMarked_delta_small hq hbig
    have hh:=mul_le_mul_of_nonneg_right he (pow_nonneg hβ.le s)
    rw [inv_pow, mul_assoc,inv_mul_cancel₀ (pow_ne_zero s hβ.ne'),mul_one] at hh
    calc
      _ ≤ (1/4:ℝ)*β^s:=hh
      _ ≤ (2:ℝ)^m*β^s/4:=by
        have he:1≤(2:ℝ)^m:=one_le_pow₀ (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right he (pow_nonneg hβ.le s)]
  change _≤wickMarkedBudget m β s/2
  have h1':(Real.exp 1*(lam+1/(s:ℝ)))^s≤wickMarkedBudget m β s/4:=h1
  linarith

end YangEvenCuts
