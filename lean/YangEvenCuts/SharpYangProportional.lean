import YangEvenCuts.SharpYangB26
namespace YangEvenCuts
open scoped BigOperators ComplexOrder Matrix
set_option maxHeartbeats 900000

theorem three_sort (a b c:ℕ):
    ∃ r s t:ℕ,r≤s∧s≤t∧
      ((a=r∧b=s∧c=t)∨(a=r∧b=t∧c=s)∨(a=s∧b=r∧c=t)∨
       (a=s∧b=t∧c=r)∨(a=t∧b=r∧c=s)∨(a=t∧b=s∧c=r)):=by
  by_cases hab:a≤b
  · by_cases hbc:b≤c
    · exact ⟨a,b,c,hab,hbc,Or.inl ⟨rfl,rfl,rfl⟩⟩
    · by_cases hac:a≤c
      · exact ⟨a,c,b,hac,by omega,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
      · exact ⟨c,a,b,by omega,hab,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))⟩
  · by_cases hac:a≤c
    · exact ⟨b,a,c,by omega,hac,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))⟩
    · by_cases hbc:b≤c
      · exact ⟨b,c,a,hbc,by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))⟩
      · exact ⟨c,b,a,by omega,by omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))))⟩

theorem sharp_yang_range_proportional (N:ℕ) (η:ℝ) (hη:0<η):
    ∃ D:ℕ,∀ a b c:ℕ,D≤a+b+c→
      η*((a+b+c:ℕ):ℝ)≤a→η*((a+b+c:ℕ):ℝ)≤b→η*((a+b+c:ℕ):ℝ)≤c→
      SharpYangRange 1 N a b c:=by
  obtain ⟨D,hD⟩:=exists_nat_ge (max ((N:ℝ)/η) (1/η^2))
  refine ⟨D,?_⟩
  intro a b c hN ha hb hc
  let m:=a+b+c
  have hD':(D:ℝ)≤m:=by exact_mod_cast hN
  have hD1:(N:ℝ)/η≤m:=(le_max_left _ _).trans (hD.trans hD')
  have hD2:1/η^2≤(m:ℝ):=(le_max_right _ _).trans (hD.trans hD')
  have Hmin:(N:ℝ)≤η*(m:ℝ):=by have H:=(div_le_iff₀ hη).mp hD1; linarith
  have Hquad:(m:ℝ)≤(η*(m:ℝ))^2:=by
    have H:=(div_le_iff₀ (sq_pos_of_pos hη)).mp hD2
    nlinarith only [mul_le_mul_of_nonneg_right H (Nat.cast_nonneg m)]
  obtain ⟨r,s,t,hrs,hst,hperm⟩:=three_sort a b c
  have Hsum:r+s+t=m:=by rcases hperm with H|H|H|H|H|H <;> rcases H with ⟨H1,H2,H3⟩ <;> unfold m <;> omega
  have hrmin:η*(m:ℝ)≤(r:ℝ):=by
    rcases hperm with H|H|H|H|H|H <;> rcases H with ⟨H1,H2,H3⟩ <;> unfold m <;> first | simpa [←H1] using ha | simpa [←H2] using hb | simpa [←H3] using hc
  have Hs:s≤m:=by omega
  have HsR:(s:ℝ)≤m:=by exact_mod_cast Hs
  have hR:N≤r:=by exact_mod_cast Hmin.trans hrmin
  have hsq:(η*(m:ℝ))^2≤(r:ℝ)^2:=pow_le_pow_left₀ (by positivity) hrmin 2
  exact ⟨r,s,t,hR,hrs,hst,by simpa only [one_mul] using HsR.trans (Hquad.trans hsq),hperm⟩

/-- The consequence in Section 1: sufficiently large proportional even cuts
satisfy the quadratic range (with C=1), uniformly for every fixed η>0. -/
theorem sharp_yang_B26_proportional (η:ℝ) (hη:0<η):
    ∃ D:ℕ,∀ a b c:ℕ,D≤a+b+c→
    η*((a+b+c:ℕ):ℝ)≤a→η*((a+b+c:ℕ):ℝ)≤b→η*((a+b+c:ℕ):ℝ)≤c→
    2≤a→0<b→0<c→
    ∀ (ρ:Matrix (DetIndex (2*(a+b+c)) (2*a+2*b)) (DetIndex (2*(a+b+c)) (2*a+2*b)) ℂ)
      (hp:ρ.PosSemidef) (ht:ρ.trace=1) (j:TensorIndex (2*(a+b+c)) (2*a)),
      ((physicalCut_positive_trace (k:=2*a) (l:=2*b) ρ hp ht).1.isHermitian.eigenvalues j)≤B26Value a b c:=by
  obtain ⟨N,hN,H⟩:=sharp_yang_B26 1 (by norm_num)
  obtain ⟨D,HD⟩:=sharp_yang_range_proportional N η hη
  refine ⟨D,?_⟩
  intro a b c hD ha hb hc h2 hbp hcp ρ hp ht j
  exact (H a b c (HD a b c hD ha hb hc) h2 hbp hcp).1 ρ hp ht |>.2.2 j

end YangEvenCuts
