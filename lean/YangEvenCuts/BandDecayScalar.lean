import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The scalar choice of commutator order in §4 and an explicit absolute
exponential off-band decay constant. No dependence on j or dimension. -/
namespace YangEvenCuts

noncomputable def decayRate : ℝ := Real.log 2 / 800

theorem decayRate_pos : 0<decayRate := by
  unfold decayRate
  positivity

theorem offBand_scalar (j k : ℕ) (hj : 1≤j) (hk : j+2≤k) :
    ∃ h : ℕ, 1≤h ∧
      40^h*(h.factorial:ℝ)*( (j:ℝ)+1+(h:ℝ))^h/
        (((k:ℝ)^2-((j:ℝ)+1)^2)^h) ≤
      80*Real.exp (-decayRate*((k:ℝ)-(j:ℝ))) := by
  let l := k-j
  have hl : 2≤l := by dsimp [l]; omega
  have hkl : k=j+l := by dsimp [l]; omega
  have hk' : (k:ℝ)=(j:ℝ)+(l:ℝ) := by exact_mod_cast hkl
  let gap : ℝ := ((k:ℝ)^2-((j:ℝ)+1)^2)
  have he : gap=((l:ℝ)-1)*((k:ℝ)+(j:ℝ)+1) := by
    dsimp [gap]; rw [hk']; ring
  have hl' : (2:ℝ)≤l := by exact_mod_cast hl
  have hj' : (1:ℝ)≤j := by exact_mod_cast hj
  have hg : 0<gap := by rw [he,hk']; exact mul_pos (by linarith) (by linarith)
  by_cases hls : l<800
  · refine ⟨1,le_rfl,?_⟩
    change 40^1*(Nat.factorial 1:ℝ)*((j:ℝ)+1+1)^1/gap^1≤_
    norm_num
    have hsmall : 40*((j:ℝ)+1+1)/gap≤40 := by
      apply (div_le_iff₀ hg).mpr
      rw [he,hk']
      nlinarith [mul_nonneg (show 0≤(l:ℝ)-2 by linarith) (show 0≤(j:ℝ) by linarith)]
    have hl800 : (l:ℝ)≤800 := by exact_mod_cast hls.le
    have hExp : (1/2:ℝ)≤Real.exp (-decayRate*((k:ℝ)-(j:ℝ))) := by
      rw [hk',show (j:ℝ)+(l:ℝ)-(j:ℝ)=l by ring]
      have hRate : -Real.log 2≤-decayRate*(l:ℝ) := by
        unfold decayRate
        have h := mul_le_mul_of_nonneg_left hl800 (show 0≤Real.log 2/800 by positivity)
        linarith
      have h := Real.exp_le_exp.mpr hRate
      rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)] at h
      norm_num at h ⊢
      linarith
    exact hsmall.trans (by rw [← neg_mul]; linarith)
  · let h := l/400
    have hl800 : 800≤l := by omega
    have hh : 1≤h := by dsimp [h]; omega
    have hupper : 400*h≤l := by dsimp [h]; omega
    have hlower : l≤800*h := by dsimp [h]; omega
    have hupper' : 400*(h:ℝ)≤l := by exact_mod_cast hupper
    have hlower' : (l:ℝ)≤800*(h:ℝ) := by exact_mod_cast hlower
    have hh' : (1:ℝ)≤h := by exact_mod_cast hh
    refine ⟨h,hh,?_⟩
    have hfact : (h.factorial:ℝ)≤(h:ℝ)^h := by exact_mod_cast Nat.factorial_le_pow h
    have hbase : 40*(h:ℝ)*((j:ℝ)+1+(h:ℝ))/gap≤(1/2:ℝ) := by
      apply (div_le_iff₀ hg).mpr
      have h1 : (j:ℝ)+1+h≤2*((k:ℝ)+(j:ℝ)+1) := by rw [hk']; linarith
      have h2 : 80*(h:ℝ)≤(1/2:ℝ)*((l:ℝ)-1) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0≤40*(h:ℝ) by positivity)
      have h4 := mul_le_mul_of_nonneg_right h2 (show 0≤(k:ℝ)+(j:ℝ)+1 by positivity)
      rw [he]
      linarith
    have hp : 0≤40*(h:ℝ)*((j:ℝ)+1+(h:ℝ))/gap := by positivity
    calc
      _ ≤ 40^h*(h:ℝ)^h*((j:ℝ)+1+(h:ℝ))^h/gap^h :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfact (by positivity)) (by positivity)) (by positivity)
      _ = (40*(h:ℝ)*((j:ℝ)+1+(h:ℝ))/gap)^h := by rw [div_pow,mul_pow,mul_pow]
      _ ≤ (1/2:ℝ)^h := pow_le_pow_left₀ hp hbase _
      _ ≤ Real.exp (-decayRate*((k:ℝ)-(j:ℝ))) := by
        rw [hk',show (j:ℝ)+l-(j:ℝ)=l by ring]
        have hRate : (h:ℝ)*(-Real.log 2)≤-decayRate*(l:ℝ) := by
          unfold decayRate
          have h := mul_le_mul_of_nonneg_left hlower' (show 0≤Real.log 2/800 by positivity)
          linarith
        have he := Real.exp_le_exp.mpr hRate
        rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)] at he
        simpa only [one_div] using he
      _ ≤ _ := by nlinarith [Real.exp_nonneg (-decayRate*((k:ℝ)-(j:ℝ)))]

#print axioms offBand_scalar
end YangEvenCuts
