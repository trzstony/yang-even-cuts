import YangEvenCuts.WickFamilySymmetricPhysical
import Mathlib.Analysis.Complex.ExponentialBounds

namespace YangEvenCuts

noncomputable def wickFamilyBeta (m:ℕ) (lam:ℝ) : ℝ :=
  4*Real.exp 1*(lam+1/(m:ℝ))

theorem wickFamilyBeta_pos {m:ℕ} (hm:0<m) {lam:ℝ} (hl:0≤lam) :
    0<wickFamilyBeta m lam:=by unfold wickFamilyBeta; positivity

theorem wickFamilyBeta_inv {m:ℕ} (hm:0<m) {lam:ℝ} (hl:0≤lam) :
    (wickFamilyBeta m lam)⁻¹≤m := by
  have hmp:0<(m:ℝ):=by exact_mod_cast hm
  have hβ:0<wickFamilyBeta m lam:=wickFamilyBeta_pos hm hl
  rw [←one_div]; apply (div_le_iff₀ hβ).mpr
  rw [mul_comm (m:ℝ)]
  unfold wickFamilyBeta
  have he:1≤4*Real.exp 1:=by linarith [Real.exp_one_gt_two]
  calc
    1 ≤ 4*Real.exp 1:=he
    _ = 4*Real.exp 1*(1/(m:ℝ))*m:=by field_simp
    _ ≤ _:=by gcongr <;> linarith

theorem wickMarked_m_range {q:ℕ} (hq:2≤q) (hbig:600002≤(q:ℝ)^(1/1000:ℝ)) :
    32≤wickM q ∧ (wickM q:ℝ)≤(q:ℝ)^(1/20:ℝ) := by
  have hq1:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  refine ⟨Nat.le_floor (by have hh:=Real.rpow_le_rpow_of_exponent_le hq1 (show (1/1000:ℝ)≤1/20 by norm_num); norm_num; linarith),Nat.floor_le (by positivity)⟩

theorem wickMarked_swap_slack {q:ℕ} (hq:2≤q) (hbig:600002≤(q:ℝ)^(1/1000:ℝ))
    {lam:ℝ} (hl:0≤lam) :
    4*(wickM q:ℝ)^2*(q:ℝ)^(-(2/5:ℝ))*
      max (wickFamilyBeta (wickM q) lam)⁻¹ (((wickFamilyBeta (wickM q) lam)⁻¹)^2)≤1/4 := by
  obtain ⟨hm,hmq⟩:=wickMarked_m_range hq hbig
  let m:=wickM q
  let β:=wickFamilyBeta m lam
  have hβ:=wickFamilyBeta_pos (m:=m) (by omega) hl
  have hβinv:=wickFamilyBeta_inv (m:=m) (by omega) hl
  have hm1:1≤(m:ℝ):=by exact_mod_cast (show 1≤m by omega)
  have hmax:max β⁻¹ ((β⁻¹)^2)≤(m:ℝ)^2:=by
    apply max_le
    · exact hβinv.trans (by nlinarith)
    · exact pow_le_pow_left₀ (inv_nonneg.mpr hβ.le) hβinv 2
  have hq1:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have hq0:0<(q:ℝ):=by positivity
  change 4*(m:ℝ)^2*(q:ℝ)^(-(2/5:ℝ))*max β⁻¹ ((β⁻¹)^2)≤1/4
  calc
    _ ≤ 4*(m:ℝ)^2*(q:ℝ)^(-(2/5:ℝ))*(m:ℝ)^2:=by gcongr
    _ = 4*(m:ℝ)^4*(q:ℝ)^(-(2/5:ℝ)):=by ring
    _ ≤ 4*((q:ℝ)^(1/20:ℝ))^4*(q:ℝ)^(-(2/5:ℝ)):=by gcongr
    _ = 4*(q:ℝ)^(-(1/5:ℝ)):=by
      rw [←Real.rpow_natCast,←Real.rpow_mul hq0.le,mul_assoc,←Real.rpow_add hq0]; norm_num
    _ ≤ 4*(q:ℝ)^(-(1/1000:ℝ)):=by gcongr <;> norm_num
    _ ≤ _:=by
      rw [Real.rpow_neg hq0.le,←div_eq_mul_inv]
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hq0 _)).mpr
      linarith

end YangEvenCuts
