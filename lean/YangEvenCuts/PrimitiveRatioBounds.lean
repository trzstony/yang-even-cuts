import YangEvenCuts.PrimitiveGramExpansion

namespace YangEvenCuts
open scoped BigOperators

noncomputable def particleFraction (d q:ℕ) : ℝ := (q:ℝ)/d

theorem particleFraction_pos (d q:ℕ) (hq:0<q) (hd:2*q≤d) :
    0<particleFraction d q:=by
  unfold particleFraction
  exact div_pos (by exact_mod_cast hq) (by exact_mod_cast (show 0<d by omega))

theorem particleFraction_le_half (d q:ℕ) (hq:0<q) (hd:2*q≤d) :
    particleFraction d q≤1/2:=by
  unfold particleFraction
  apply (div_le_iff₀ (by exact_mod_cast (show 0<d by omega))).mpr
  have h:(2:ℝ)*(q:ℝ)≤d:=by exact_mod_cast hd
  linarith

theorem primitiveRatio_upper (d q i j:ℕ) (hq:0<q) (hd:2*q≤d) (hij:i≤j) (hjq:j≤q) :
    primitiveRatio d q i j≤particleFraction d q^(j-i) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simp [primitiveRatio_self]
  | succ k ih =>
    have hj:i+k<q:=by omega
    have h:=primitiveRatio_step d q i (i+k) hd (by omega) hj
    have hden:0<(d:ℝ)-2*(i:ℝ)-((i+k-i:ℕ):ℝ):=by
      have hh:0<d-2*i-k:=by omega
      have hc:(0:ℝ)<(d-2*i-k:ℕ):=by exact_mod_cast hh
      push_cast [Nat.cast_sub (show k≤d-2*i by omega),Nat.cast_sub (show 2*i≤d by omega)] at hc
      simpa only [Nat.add_sub_cancel_left] using hc
    have hrat:((q-(i+k):ℕ):ℝ)/((d:ℝ)-2*(i:ℝ)-((i+k-i:ℕ):ℝ))≤particleFraction d q:=by
      unfold particleFraction
      apply (div_le_div_iff₀ hden (by exact_mod_cast (show 0<d by omega))).2
      push_cast [Nat.cast_sub (show i+k≤q by omega)]
      rw [Nat.add_sub_cancel_left]
      have hd':2*(q:ℝ)≤(d:ℝ):=by exact_mod_cast hd
      nlinarith [mul_nonneg (sub_nonneg.mpr hd') (show 0≤(i:ℝ)+(k:ℝ) by positivity),mul_nonneg (show 0≤(q:ℝ) by positivity) (show 0≤(k:ℝ) by positivity)]
    have he:primitiveRatio d q i (i+k+1)=
      primitiveRatio d q i (i+k)*(((q-(i+k):ℕ):ℝ)/((d:ℝ)-2*(i:ℝ)-((i+k-i:ℕ):ℝ))) := by
      -- use the proved one-step equality, with positive denominator
      have hh:= (eq_div_iff hden.ne').2 h
      rw [hh]
      ring
    rw [show i+(k+1)=i+k+1 by omega,he,show i+k+1-i=k+1 by omega,pow_succ]
    have hih:=ih (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hih
    exact mul_le_mul hih hrat (by positivity) (pow_nonneg (particleFraction_pos d q hq hd).le _)

theorem primitiveRatio_lower_product (d q i j:ℕ) (hq:0<q) (hd:2*q≤d) (hij:i≤j) (hj:q≥j) (h2j:2*j≤q) :
    (((q:ℝ)-(j:ℝ))/(d:ℝ))^(j-i)≤primitiveRatio d q i j := by
  -- Fix the desired upper index and bound every factor uniformly.
  have haux:∀ k:ℕ,k≤j-i→(((q:ℝ)-(j:ℝ))/(d:ℝ))^k≤primitiveRatio d q i (i+k):=by
    intro k
    induction k with
    | zero => intro _; simp [primitiveRatio_self]
    | succ k ih =>
      intro hk
      have hqk:i+k<q:=by omega
      have H:=primitiveRatio_step d q i (i+k) hd (by omega) hqk
      have hden:0<(d:ℝ)-2*(i:ℝ)-((i+k-i:ℕ):ℝ):=by
        have hh:0<d-2*i-k:=by omega
        have hc:(0:ℝ)<(d-2*i-k:ℕ):=by exact_mod_cast hh
        push_cast [Nat.cast_sub (show k≤d-2*i by omega),Nat.cast_sub (show 2*i≤d by omega)] at hc
        simpa only [Nat.add_sub_cancel_left] using hc
      have he:primitiveRatio d q i (i+k+1)=
          primitiveRatio d q i (i+k)*(((q-(i+k):ℕ):ℝ)/((d:ℝ)-2*(i:ℝ)-((i+k-i:ℕ):ℝ))) := by
        have hh:=(eq_div_iff hden.ne').2 H
        rw [hh]
        ring
      have hratio:((q:ℝ)-(j:ℝ))/(d:ℝ)≤((q-(i+k):ℕ):ℝ)/((d:ℝ)-2*(i:ℝ)-((i+k-i:ℕ):ℝ)):=by
        apply (div_le_div_iff₀ (by exact_mod_cast (show 0<d by omega)) hden).2
        push_cast [Nat.cast_sub (show i+k≤q by omega)]
        rw [Nat.add_sub_cancel_left]
        have hjq:(j:ℝ)≤q:=by exact_mod_cast hj
        have hjik:(i:ℝ)+(k:ℝ)≤j:=by exact_mod_cast (show i+k≤j by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr hjq) (show 0≤2*(i:ℝ)+(k:ℝ) by positivity),
          mul_nonneg (show 0≤(d:ℝ) by positivity) (sub_nonneg.mpr hjik)]
      rw [pow_succ,show i+(k+1)=i+k+1 by omega,he]
      have hbase:0≤((q:ℝ)-(j:ℝ))/(d:ℝ):=by
        apply div_nonneg (sub_nonneg.mpr (by exact_mod_cast hj)) (by positivity)
      exact mul_le_mul (ih (by omega)) hratio hbase (primitiveRatio_nonneg _ _ _ _)
  simpa only [Nat.add_sub_of_le hij] using haux (j-i) le_rfl

end YangEvenCuts
