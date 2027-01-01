import YangEvenCuts.TransportRoundKernel
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 450000

theorem transportRoundClamp_eq (m l:ℤ) (h:-m≤l) (h':l≤m):transportRoundClamp m l=l:=by
  unfold transportRoundClamp
  rw [min_eq_right h',max_eq_right h]

theorem transportRoundClamp_lower (m l:ℤ) (hm:0≤m) (h:l≤ -m):transportRoundClamp m l= -m:=by
  unfold transportRoundClamp
  rw [min_eq_right (by omega),max_eq_left h]

theorem transportRoundClamp_upper (m l:ℤ) (hm:0≤m) (h:m≤l):transportRoundClamp m l=m:=by
  unfold transportRoundClamp
  rw [min_eq_left h,max_eq_right (by omega)]

theorem transportRoundWeight_formula (m:ℤ) (hm:0≤m) (F:ℤ→ℂ) (x:ℝ):
    (∑ l∈Finset.Icc (-m) m,(transportRoundWeight m l x:ℂ)*F l)=
      ((1-transportFrac x:ℝ):ℂ)*F (transportRoundClamp m ⌊x⌋)+
        (transportFrac x:ℂ)*F (transportRoundClamp m (⌊x⌋+1)):=by
  classical
  unfold transportRoundWeight
  simp only [Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  simp_rw [show ∀ (c:ℝ) (l l':ℤ),(↑(if l'=l then c else 0):ℂ)*F l =
    if l=l' then (c:ℂ)*F l else 0 by intro c l l'; by_cases h:l=l' <;> simp [h,eq_comm]]
  rw [Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp [transportRoundClamp_mem m _ hm]

theorem transportInterp1_round_sum (m:ℤ) (hm:0≤m) (F:ℤ→ℂ) (x:ℝ):
    transportInterp1 m F x=∑ l∈Finset.Icc (-m) m,(transportRoundWeight m l x:ℂ)*F l:=by
  rw [transportRoundWeight_formula m hm]
  have hm':0≤(m:ℝ):=by exact_mod_cast hm
  by_cases hlow:x< -(m:ℝ)
  · have hk:⌊x⌋+1≤ -m:=by
      have hh:((⌊x⌋:ℤ):ℝ) < -(m:ℝ):=(Int.floor_le x).trans_lt hlow
      have hh':⌊x⌋< -m:=by exact_mod_cast hh
      omega
    rw [transportInterp1,transportClamp_lower m hm x hlow.le,←Int.cast_neg,transportLerp_floor,
      transportRoundClamp_lower m ⌊x⌋ hm (by omega),transportRoundClamp_lower m _ hm hk]
    push_cast
    ring
  · by_cases hhigh:(m:ℝ)≤x
    · have hk:m≤⌊x⌋:=Int.le_floor.mpr hhigh
      rw [transportInterp1,transportClamp_upper m hm x hhigh,transportLerp_floor,
        transportRoundClamp_upper m _ hm hk,transportRoundClamp_upper m _ hm (by omega)]
      push_cast
      ring
    · have hx₁:-(m:ℝ)≤x:=le_of_not_gt hlow
      have hx₂:x<(m:ℝ):=lt_of_not_ge hhigh
      have h₁:-m≤⌊x⌋:=Int.le_floor.mpr (by simpa only [Int.cast_neg] using hx₁)
      have h₂:⌊x⌋<m:=by exact_mod_cast (Int.floor_le x).trans_lt hx₂
      rw [transportInterp1,transportClamp_eq m x hx₁ hx₂.le,transportLerp,
        transportRoundClamp_eq m _ h₁ h₂.le,transportRoundClamp_eq m _ (by omega) (by omega)]

theorem transportInterp2_round_sum (m n:ℤ) (hm:0≤m) (hn:0≤n) (F:ℤ→ℤ→ℂ) (x y:ℝ):
    transportInterp2 m n F x y=
      ∑ l∈Finset.Icc (-m) m,∑ j∈Finset.Icc (-n) n,
        ((transportRoundWeight m l x*transportRoundWeight n j y:ℝ):ℂ)*F l j:=by
  unfold transportInterp2
  rw [transportInterp1_round_sum m hm]
  simp_rw [transportInterp1_round_sum n hn,Finset.mul_sum,Complex.ofReal_mul,mul_assoc]
end YangEvenCuts
