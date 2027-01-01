import YangEvenCuts.PrimitiveBinomialMode

namespace YangEvenCuts
open scoped BigOperators

theorem primitiveBinomial_mode_lower (n i:ℕ) (hi:i≤n) (t:ℝ) (ht:0<t) (ht1:t<1)
    (hl:(i:ℝ)≤((n:ℝ)+1)*t) (hu:((n:ℝ)+1)*t≤(i:ℝ)+1) :
    (12*Real.sqrt (1+(n:ℝ)*t))⁻¹≤primitiveBinomialMass n t i := by
  let μ:ℝ:=(n:ℝ)*t
  let b:=Real.sqrt (1+μ)
  have hμ:0≤μ:=by dsimp [μ]; positivity
  have hb:1≤b:=by
    calc
      1=Real.sqrt 1:=Real.sqrt_one.symm
      _≤b:=Real.sqrt_le_sqrt (by linarith)
  have hb2:b^2=1+μ:=Real.sq_sqrt (by linarith)
  let K:=⌈2*b⌉₊+1
  let S:Finset ℕ:= (Finset.range (n+1)).filter (fun j=>j∈Finset.Icc (i-K) (i+K))
  let T:Finset ℕ:=Finset.range (n+1)\S
  have hK:2*b+1≤(K:ℝ):=by
    dsimp [K]; push_cast
    linarith [Nat.le_ceil (2*b)]
  have hK2:(K:ℝ)<2*b+2:=by
    dsimp [K]; push_cast
    linarith [Nat.ceil_lt_add_one (show 0≤2*b by linarith)]
  have hiμ₁:(i:ℝ)≤μ+1:=by dsimp [μ]; linarith
  have hiμ₂:μ≤(i:ℝ)+1:=by dsimp [μ]; linarith
  have hfar:∀ j∈T,4*b^2≤((j:ℝ)-μ)^2:=by
    intro j hj
    have hmem:=Finset.mem_sdiff.mp hj
    have hnot:¬(i-K ≤ j ∧ j ≤ i+K):=by
      intro hf
      exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1,Finset.mem_Icc.mpr hf⟩)
    by_cases hleft:i-K≤j
    · have hright:i+K<j:=lt_of_not_ge (fun h=>hnot ⟨hleft,h⟩)
      have hr:(i:ℝ)+(K:ℝ)<j:=by exact_mod_cast hright
      have hh:2*b≤(j:ℝ)-μ:=by linarith
      nlinarith [mul_nonneg (show 0≤(j:ℝ)-μ-2*b by linarith) (show 0≤(j:ℝ)-μ+2*b by linarith)]
    · have hleft':j+K < i :=by omega
      have hl:(j:ℝ)+(K:ℝ) < (i:ℝ) :=by exact_mod_cast hleft'
      have hh:2*b≤μ-(j:ℝ):=by linarith
      nlinarith [mul_nonneg (show 0≤μ-(j:ℝ)-2*b by linarith) (show 0≤μ-(j:ℝ)+2*b by linarith)]
  have htail:4*b^2*(∑ j∈T,primitiveBinomialMass n t j)≤μ*(1-t):=by
    rw [Finset.mul_sum,← primitiveBinomial_variance n t]
    have hsubT:T⊆Finset.range (n+1):=Finset.sdiff_subset
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsubT (fun j _ _=>mul_nonneg (sq_nonneg _) (primitiveBinomialMass_nonneg n t ht.le ht1.le j)))
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (hfar j hj) (primitiveBinomialMass_nonneg n t ht.le ht1.le j)
  have htail2:∑ j∈T,primitiveBinomialMass n t j≤1/4:=by
    have hle:μ*(1-t)≤b^2:=by nlinarith [mul_nonneg hμ ht.le]
    have hh:0<4*b^2:=by nlinarith
    apply le_of_mul_le_mul_right _ hh
    nlinarith [htail,hle]
  have hsub:S⊆Finset.range (n+1):=Finset.filter_subset _ _
  have hsplit:(∑ j∈T,primitiveBinomialMass n t j)+(∑ j∈S,primitiveBinomialMass n t j)=1:=by
    rw [show T=Finset.range (n+1)\S from rfl,Finset.sum_sdiff hsub]
    exact primitiveBinomial_sum n t
  have hmass:3/4≤∑ j∈S,primitiveBinomialMass n t j:=by linarith
  have hcard:S.card≤2*K+1:=by
    have hss:S⊆Finset.Icc (i-K) (i+K):=fun j hj=>(Finset.mem_filter.mp hj).2
    have h:=Finset.card_le_card hss
    rw [Nat.card_Icc] at h
    omega
  have hcardr:(S.card:ℝ)≤9*b:=by
    have h: (S.card:ℝ)≤2*(K:ℝ)+1:=by exact_mod_cast hcard
    linarith
  have hmax:=primitiveBinomial_mode n i hi t ht ht1 hl hu
  have hs:∑ j∈S,primitiveBinomialMass n t j≤(S.card:ℝ)*primitiveBinomialMass n t i:=by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    exact hmax j (by have :=Finset.mem_range.mp (hsub hj); omega)
  have hnon:=primitiveBinomialMass_nonneg n t ht.le ht1.le i
  have hh:=hmass.trans (hs.trans (mul_le_mul_of_nonneg_right hcardr hnon))
  change (12*b)⁻¹≤_
  -- Rearrange 3/4 <= 9 b p.
  rw [inv_eq_one_div]
  apply (div_le_iff₀ (show 0<12*b by linarith)).2
  nlinarith

end YangEvenCuts
