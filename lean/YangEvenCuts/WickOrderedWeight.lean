import YangEvenCuts.WickOrderedSequence
import YangEvenCuts.WickOneBodyWeight

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem exp_partial_le (x:ℝ) (hx:0≤x) (m:ℕ) :
    (∑ l∈Finset.range (m+1),x^l/(l.factorial:ℝ))≤Real.exp x := by
  have h:HasSum (fun l:ℕ=>(l.factorial:ℝ)⁻¹*x^l) (Real.exp x):=by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' x).hasSum
  rw [←h.tsum_eq]
  simp_rw [div_eq_mul_inv,mul_comm (x^_)]
  exact h.summable.sum_le_tsum _ (fun _ _=>by positivity)

theorem wickOrderedH_weight (T X:WickOp d) (C K u:ℝ) (hC:0≤C) (hK:0≤K) (hu:0≤u)
    (ξ:Reused.Fk (Fin d)) (m:ℕ) (hbound:∀ h l:ℕ,‖((wickCommLinear T)^l) X ((T^h) ξ)‖≤C*K^l*‖(T^h) ξ‖) :
    Real.sqrt (orderedH T m (X ξ) u)≤C*Real.exp (u*K)*Real.sqrt (orderedH T m ξ u) := by
  have hCexp:0≤C*Real.exp (u*K)*Real.sqrt (orderedH T m ξ u):=by positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨hCexp,?_⟩
  let f:ℕ→ℝ:=fun l=>(u*K)^l/(l.factorial:ℝ)
  let g:=wickOrderedSeq T ξ u
  have hf:∀ l,0≤f l:=fun l=>by unfold f; positivity
  rw [orderedH_seq,mul_pow,mul_pow,Real.sq_sqrt (orderedH_nonneg _ _ _ _),orderedH_seq]
  calc
    _ ≤ ∑ h∈Finset.range (m+1),(C*finiteConv m f g h)^2 := by
      apply Finset.sum_le_sum
      intro h hh
      rw [finiteConv_range _ _ _ _ (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hh))]
      exact pow_le_pow_left₀ (wickOrderedSeq_nonneg T _ u hu h) (wickOrderedSeq_term T X C K u hC hK hu ξ hbound h) _
    _ = C^2*(∑ h∈Finset.range (m+1),(finiteConv m f g h)^2):=by simp only [mul_pow,Finset.mul_sum]
    _ ≤ C^2*((∑ l∈Finset.range (m+1),f l)^2*(∑ h∈Finset.range (m+1),g h^2)) :=
      mul_le_mul_of_nonneg_left (finiteConv_l2 m f g hf) (by positivity)
    _ ≤ _ := by
      have he: (∑ l∈Finset.range (m+1),f l)^2≤(Real.exp (u*K))^2:=
        pow_le_pow_left₀ (Finset.sum_nonneg fun i _=>hf i) (exp_partial_le (u*K) (by positivity) m) _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Finset.sum_nonneg fun i _=>sq_nonneg _)) (by positivity)

theorem wickLower_ordered_weight (b:ℝ) {a q n:ℕ} {d':ℕ} (hq:2≤q) (ha:a≤q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*d'):ℝ)≤q)
    (w:Form (2*d') 2) (v:Form ((2*d')+(2*d')) a) (ξ:Reused.Fk (Fin (2*d')))
    (hξ:FockDegreeLE (2*q) ξ) (u:ℝ) (hu:0≤u) :
    Real.sqrt (orderedH (twoFormLower w) n (wickFock b (gradeEmbed v) ξ) u)≤
      ((q:ℝ)^(6*a)*‖gradeEmbed v‖)*Real.exp (u*(2*(a+1:ℝ)*Real.sqrt (2*normSq w)))*
      Real.sqrt (orderedH (twoFormLower w) n ξ u) := by
  let T:=twoFormLower w
  let M:=lowerLabelMatrix (lowerSkewMatrix w)
  let C:ℝ:=(q:ℝ)^(6*a)*‖gradeEmbed v‖
  let K:ℝ:=2*(a+1:ℝ)*Real.sqrt (wickHSsq M)
  have hM:∀ t,wickComm T (wickLetter (2*d') t)=wickLetterLinear (fun s=>M s t):=twoFormLower_letter_comm w
  have ht:∀ x:Reused.Fk (Fin (2*d')),FockDegreeLE (2*q) x→FockDegreeLE (2*q) (T x):=by
    intro x hx
    rw [show T=physicalSkewLower (lowerSkewMatrix w) from (physicalSkewLower_twoForm w).symm]
    exact physicalSkewLower_support _ _ x hx
  have hbound:∀ h l:ℕ,‖((wickCommLinear T)^l) (wickFock b (gradeEmbed v)) ((T^h) ξ)‖≤C*K^l*‖(T^h) ξ‖:=by
    intro h l
    have he:=wickComm_iter_bound b hq ha hb hb' (by push_cast; exact hd) T M hM v l _ (wickOp_pow_support T _ ht ξ hξ h)
    exact he.trans (by dsimp [C,K]; ring_nf; exact le_rfl)
  have he:=wickOrderedH_weight T (wickFock b (gradeEmbed v)) C K u (by dsimp [C]; positivity) (by dsimp [K]; positivity) hu ξ n hbound
  exact he.trans_eq (by dsimp [C,K,M,T]; rw [twoFormLower_label_HS])

end
end YangEvenCuts
