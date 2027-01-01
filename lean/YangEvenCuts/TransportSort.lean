import YangEvenCuts.TransportRhoEntropy
namespace YangEvenCuts
set_option maxHeartbeats 350000

theorem transport_sort_pair_bounds (a b x y:ℕ) (hab:a≤b) (L U:ℝ) (hL:0≤L) (hU:0≤U)
    (hx:L*a≤(x:ℝ) ∧ (x:ℝ)≤U*a) (hy:L*b≤(y:ℝ) ∧ (y:ℝ)≤U*b):
    (L*a≤(min x y:ℕ) ∧ ((min x y:ℕ):ℝ)≤U*a) ∧
    (L*b≤(max x y:ℕ) ∧ ((max x y:ℕ):ℝ)≤U*b):=by
  have hab':(a:ℝ)≤b:=by exact_mod_cast hab
  have h₁:=mul_le_mul_of_nonneg_left hab' hL
  have h₂:=mul_le_mul_of_nonneg_left hab' hU
  by_cases h:x≤y
  · rw [min_eq_left h,max_eq_right h]
    exact ⟨hx,hy⟩
  · have hh:y≤x:=by omega
    have hh':(y:ℝ)≤x:=by exact_mod_cast hh
    rw [min_eq_right hh,max_eq_left hh]
    exact ⟨⟨h₁.trans hy.1,hh'.trans hx.2⟩,⟨hy.1.trans hh',hx.2.trans h₂⟩⟩

theorem transport_sort_rho12 (x y z:ℕ):
    transportRho (min x y) (max x y) z=transportRho x y z:=by
  by_cases h:x≤y
  · simp [min_eq_left h,max_eq_right h]
  · have h':y≤x:=by omega
    rw [min_eq_right h',max_eq_left h',transportRho_swap12]

theorem transport_sort_rho23 (x y z:ℕ):
    transportRho x (min y z) (max y z)=transportRho x y z:=by
  by_cases h:y≤z
  · simp [min_eq_left h,max_eq_right h]
  · have h':z≤y:=by omega
    rw [min_eq_right h',max_eq_left h',transportRho_swap23]

theorem transport_sort_bounds (r s t x y z:ℕ) (hrs:r≤s) (hst:s≤t)
    (L U:ℝ) (hL:0≤L) (hU:0≤U)
    (hx:L*r≤(x:ℝ) ∧ (x:ℝ)≤U*r) (hy:L*s≤(y:ℝ) ∧ (y:ℝ)≤U*s)
    (hz:L*t≤(z:ℝ) ∧ (z:ℝ)≤U*t):
    ∃ a b c:ℕ,a≤b ∧ b≤c ∧ a+b+c=x+y+z ∧ transportRho a b c=transportRho x y z ∧
      (L*r≤(a:ℝ) ∧ (a:ℝ)≤U*r) ∧ (L*s≤(b:ℝ) ∧ (b:ℝ)≤U*s) ∧
      (L*t≤(c:ℝ) ∧ (c:ℝ)≤U*t):=by
  let X:=min x y
  let Y:=max x y
  let B:=min Y z
  let C:=max Y z
  let a:=min X B
  let b:=max X B
  obtain ⟨hX,hY⟩:=transport_sort_pair_bounds r s x y hrs L U hL hU hx hy
  obtain ⟨hB,hC⟩:=transport_sort_pair_bounds s t Y z hst L U hL hU hY hz
  obtain ⟨ha,hb⟩:=transport_sort_pair_bounds r s X B hrs L U hL hU hX hB
  have hXY:X≤Y:=min_le_max
  have hBC:B≤C:=min_le_max
  have hYC:Y≤C:=le_max_left _ _
  have hab:a≤b:=min_le_max
  have hbc:b≤C:=max_le (hXY.trans hYC) hBC
  have hsum:a+b+C=x+y+z:=by
    unfold a b C B X Y
    omega
  have hρ:transportRho a b C=transportRho x y z:=by
    unfold a b
    rw [transport_sort_rho12]
    unfold B C
    rw [transport_sort_rho23]
    unfold X Y
    exact transport_sort_rho12 x y z
  exact ⟨a,b,C,hab,hbc,hsum,hρ,ha,hb,hC⟩
end YangEvenCuts
