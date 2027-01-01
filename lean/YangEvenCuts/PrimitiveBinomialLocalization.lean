import YangEvenCuts.PrimitiveEUpper

namespace YangEvenCuts
open scoped BigOperators

noncomputable def primitiveBinomialBand (n:ℕ) (t:ℝ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun j:ℕ=> (n:ℝ)*t/2≤(j:ℝ) ∧ (j:ℝ)≤3*((n:ℝ)*t)/2)

noncomputable def primitiveBinomialTail (n:ℕ) (t:ℝ) : Finset ℕ :=
  Finset.range (n+1)\primitiveBinomialBand n t

theorem primitiveBinomialBand_subset (n:ℕ) (t:ℝ) :
    primitiveBinomialBand n t⊆Finset.range (n+1):=Finset.filter_subset _ _

theorem primitiveBinomialTail_bound (n:ℕ) (t:ℝ) (ht:0≤t) (ht1:t≤1) :
    ∑ j∈primitiveBinomialTail n t,primitiveBinomialMass n t j≤2*Real.exp (-(n:ℝ)*t/12) := by
  let A:Finset ℕ:=(Finset.range (n+1)).filter (fun j:ℕ=>(j:ℝ)≤(n:ℝ)*t/2)
  let B:Finset ℕ:=(Finset.range (n+1)).filter (fun j:ℕ=>3*((n:ℝ)*t)/2≤(j:ℝ))
  have hs:primitiveBinomialTail n t⊆A∪B:=by
    intro j hj
    have h:=Finset.mem_sdiff.mp hj
    have hnot:¬((n:ℝ)*t/2≤(j:ℝ) ∧ (j:ℝ)≤3*((n:ℝ)*t)/2):=fun h' =>h.2 (Finset.mem_filter.mpr ⟨h.1,h'⟩)
    rw [Finset.mem_union]
    by_cases he:(j:ℝ)≤(n:ℝ)*t/2
    · exact Or.inl (Finset.mem_filter.mpr ⟨h.1,he⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨h.1,by linarith [show ¬(j:ℝ)≤3*((n:ℝ)*t)/2 from fun hh=>hnot ⟨by linarith,hh⟩]⟩)
  have h₁:=Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _=>primitiveBinomialMass_nonneg n t ht ht1 j)
  have h₂:∑ j∈A∪B,primitiveBinomialMass n t j≤
      (∑ j∈A,primitiveBinomialMass n t j)+(∑ j∈B,primitiveBinomialMass n t j):=by
    have h:=Finset.sum_union_inter (s₁:=A) (s₂:=B) (f:=primitiveBinomialMass n t)
    linarith [Finset.sum_nonneg (s:=A∩B) (fun j _=>primitiveBinomialMass_nonneg n t ht ht1 j)]
  exact h₁.trans (h₂.trans (by linarith [primitiveBinomial_lowerTail n t ht ht1,primitiveBinomial_upperTail n t ht ht1]))

theorem primitiveBinomial_weighted_sqrt_bound (n:ℕ) (t:ℝ) (ht:0≤t) (ht1:t≤1)
    (S:Finset ℕ) (hS:S⊆Finset.range (n+1)) :
    (∑ j∈S,primitiveBinomialMass n t j*Real.sqrt (1+(j:ℝ)))^2≤
      (∑ j∈S,primitiveBinomialMass n t j)*(1+(n:ℝ)*t) := by
  let w:=primitiveBinomialMass n t
  have hw:∀j,0≤w j:=primitiveBinomialMass_nonneg n t ht ht1
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) S (fun j=>Real.sqrt (w j))
    (fun j=>Real.sqrt (w j)*Real.sqrt (1+(j:ℝ)))
  -- Rewrite each factor before applying the exact first-moment sum.
  have he₁: (∑ j∈S,Real.sqrt (w j)*(Real.sqrt (w j)*Real.sqrt (1+(j:ℝ))))=
      ∑ j∈S,w j*Real.sqrt (1+(j:ℝ)):=by
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc,Real.mul_self_sqrt (hw j)]
  have he₂:(∑ j∈S,Real.sqrt (w j)^2)=∑ j∈S,w j:=by
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.sq_sqrt (hw j)]
  have he₃:(∑ j∈S,(Real.sqrt (w j)*Real.sqrt (1+(j:ℝ)))^2)=
      ∑ j∈S,w j*(1+(j:ℝ)):=by
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow,Real.sq_sqrt (hw j),Real.sq_sqrt (by positivity)]
  rw [he₁,he₂,he₃] at hc
  change _≤_
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun j _=>hw j))
  apply (Finset.sum_le_sum_of_subset_of_nonneg hS (fun j _ _=>mul_nonneg (hw j) (by positivity))).trans_eq
  have he:(∑ j∈Finset.range (n+1),w j*(1+(j:ℝ)))=
      (∑ j∈Finset.range (n+1),w j)+(∑ j∈Finset.range (n+1),(j:ℝ)*w j):=by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,show w=primitiveBinomialMass n t from rfl,primitiveBinomial_sum,primitiveBinomial_mean]

theorem primitiveBinomial_tail_sqrt (n:ℕ) (t:ℝ) (ht:0≤t) (ht1:t≤1) :
    ∑ j∈primitiveBinomialTail n t,primitiveBinomialMass n t j*Real.sqrt (1+(j:ℝ))≤
      2*Real.sqrt (1+(n:ℝ)*t)*Real.exp (-(n:ℝ)*t/24) := by
  let T:=primitiveBinomialTail n t
  have hsub:T⊆Finset.range (n+1):=Finset.sdiff_subset
  have h:=primitiveBinomial_weighted_sqrt_bound n t ht ht1 T hsub
  apply le_of_sq_le_sq _ (by positivity)
  apply h.trans
  apply (mul_le_mul_of_nonneg_right (primitiveBinomialTail_bound n t ht ht1) (by positivity)).trans
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← Real.exp_nat_mul]
  have he:(2:ℝ)*(-(n:ℝ)*t/24)=-(n:ℝ)*t/12:=by ring
  norm_num only [Nat.cast_ofNat] at ⊢
  rw [he]
  nlinarith [mul_nonneg (Real.exp_pos (-(n:ℝ)*t/12)).le (show 0≤1+(n:ℝ)*t by positivity)]

end YangEvenCuts
