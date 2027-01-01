import YangEvenCuts.PrimitiveBinomialLocalization

namespace YangEvenCuts
open scoped BigOperators

theorem primitiveBinomial_weighted_find (n:ℕ) (t δ:ℝ) (ht:0≤t) (ht1:t≤1) (hδ:0<δ)
    (g:ℕ→ℝ) (hlo:δ≤∑ j∈Finset.range (n+1),primitiveBinomialMass n t j*g j)
    (htail:∑ j∈primitiveBinomialTail n t,primitiveBinomialMass n t j*g j≤δ/2) :
    ∃ j∈primitiveBinomialBand n t,δ/4≤g j := by
  classical
  let S:=primitiveBinomialBand n t
  let T:=primitiveBinomialTail n t
  let w:=primitiveBinomialMass n t
  have hs:S⊆Finset.range (n+1):=primitiveBinomialBand_subset n t
  have hw:∑ j∈S,w j≤1:=by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _=>primitiveBinomialMass_nonneg n t ht ht1 j)).trans_eq
    exact primitiveBinomial_sum n t
  by_contra! hn
  have he:∑ j∈S,w j*g j≤δ/4:=by
    calc
      _ ≤ ∑ j∈S,w j*(δ/4):=by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hn j hj).le (primitiveBinomialMass_nonneg n t ht ht1 j)
      _ = (∑ j∈S,w j)*(δ/4):=by rw [Finset.sum_mul]
      _ ≤ δ/4:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (by positivity:0≤δ/4)
  have hsplit:(∑ j∈T,w j*g j)+(∑ j∈S,w j*g j)=∑ j∈Finset.range (n+1),w j*g j:=Finset.sum_sdiff hs
  change δ≤∑ j∈Finset.range (n+1),w j*g j at hlo
  change ∑ j∈T,w j*g j≤δ/2 at htail
  linarith

theorem primitive_first_localize (f:Form d q) (hf:normSq f=1) (hqd:q≤d) (t δ:ℝ) (ht:0≤t) (ht1:t≤1) (hδ:0<δ)
    (hr:δ≤startingReturn f t) (hsmall:24*Real.sqrt (1+(q:ℝ)*t)*Real.exp (-(q:ℝ)*t/24)≤δ/2) :
    ∃ j:ℕ,j≤q ∧ (q:ℝ)*t/2≤(j:ℝ) ∧ (j:ℝ)≤3*((q:ℝ)*t)/2 ∧ δ/4≤normalizedSectorPurity f j := by
  have ht' : ∑ j∈primitiveBinomialTail q t,primitiveBinomialMass q t j*normalizedSectorPurity f j≤δ/2:=by
    calc
      _ ≤ ∑ j∈primitiveBinomialTail q t,primitiveBinomialMass q t j*(12*Real.sqrt (1+(j:ℝ))):=by
        apply Finset.sum_le_sum
        intro j hj
        have hjq:j≤q:=by
          have h:=Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
          omega
        exact mul_le_mul_of_nonneg_left (normalizedSectorPurity_mode_bound f hf hqd j hjq) (primitiveBinomialMass_nonneg q t ht ht1 j)
      _ = 12*(∑ j∈primitiveBinomialTail q t,primitiveBinomialMass q t j*Real.sqrt (1+(j:ℝ))):=by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ _:=by
        have h:=mul_le_mul_of_nonneg_left (primitiveBinomial_tail_sqrt q t ht ht1) (by norm_num:0≤(12:ℝ))
        apply h.trans
        convert hsmall using 1 <;> ring
  rw [startingReturn_binomial] at hr
  obtain ⟨j,hj,he⟩:=primitiveBinomial_weighted_find q t δ ht ht1 hδ (normalizedSectorPurity f) hr ht'
  obtain ⟨hj',hlo,hhi⟩:=Finset.mem_filter.mp hj
  exact ⟨j,by have :=Finset.mem_range.mp hj'; omega,hlo,hhi,he⟩

theorem primitive_second_localize (f:Form d q) (hf:normSq f=1) (hq:0<q) (hd:2*q≤d)
    (j:ℕ) (hj:4*j≤q) (δ:ℝ) (hδ:0<δ)
    (hr:δ≤normalizedSectorPurity f j)
    (hsmall:576*(1+(j:ℝ))*Real.exp (8*(j:ℝ)^2/(q:ℝ)-((j:ℝ)*(1-particleFraction d q))/12)≤δ/2) :
    ∃ i:ℕ,i≤j ∧ (j:ℝ)*(1-particleFraction d q)/2≤(i:ℝ) ∧ δ/4≤primitiveE f i := by
  let t:=1-particleFraction d q
  have ht:0≤t:=by linarith [particleFraction_le_half d q hq hd]
  have ht1:t≤1:=by linarith [particleFraction_pos d q hq hd]
  have ht' : ∑ i∈primitiveBinomialTail j t,primitiveBinomialMass j t i*primitiveE f i≤δ/2:=by
    calc
      _ ≤ ∑ i∈primitiveBinomialTail j t,primitiveBinomialMass j t i*(288*(1+(j:ℝ))*Real.exp (8*(j:ℝ)^2/(q:ℝ))):=by
        apply Finset.sum_le_sum
        intro i hi
        have hij:i≤j:=by have :=Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1; omega
        apply mul_le_mul_of_nonneg_left _ (primitiveBinomialMass_nonneg j t ht ht1 i)
        apply (primitiveE_upper_small f hf hq hd i (by omega)).trans
        have hir:(i:ℝ)≤j:=by exact_mod_cast hij
        have hqn:0<(q:ℝ):=by exact_mod_cast hq
        have he:Real.exp (8*(i:ℝ)^2/(q:ℝ))≤Real.exp (8*(j:ℝ)^2/(q:ℝ)):=by
          apply Real.exp_le_exp.mpr
          apply (div_le_div_iff_of_pos_right hqn).2
          nlinarith [mul_nonneg (sub_nonneg.mpr hir) (show 0≤(i:ℝ)+(j:ℝ) by positivity)]
        exact mul_le_mul (by linarith) he (Real.exp_pos _).le (by positivity)
      _ = (288*(1+(j:ℝ))*Real.exp (8*(j:ℝ)^2/(q:ℝ)))*(∑ i∈primitiveBinomialTail j t,primitiveBinomialMass j t i):=by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ _:=by
        have h:=mul_le_mul_of_nonneg_left (primitiveBinomialTail_bound j t ht ht1)
          (by positivity:0≤288*(1+(j:ℝ))*Real.exp (8*(j:ℝ)^2/(q:ℝ)))
        apply h.trans
        change _≤_
        have he:288*(1+(j:ℝ))*Real.exp (8*(j:ℝ)^2/(q:ℝ))*(2*Real.exp (-(j:ℝ)*t/12))=
            576*(1+(j:ℝ))*Real.exp (8*(j:ℝ)^2/(q:ℝ)-(j:ℝ)*t/12):=by rw [sub_eq_add_neg,Real.exp_add,show -((j:ℝ)*t/12)= -(j:ℝ)*t/12 by ring]; ring
        rw [he]
        exact hsmall
  have hr':δ≤∑ i∈Finset.range (j+1),primitiveBinomialMass j t i*primitiveE f i:=by
    apply hr.trans
    have h:=normalizedSectorPurity_upper f hd hq j (by omega)
    unfold primitiveBinomialMass t
    simp only [sub_sub_cancel] 
    exact h
  obtain ⟨i,hi,he⟩:=primitiveBinomial_weighted_find j t δ ht ht1 hδ (primitiveE f) hr' ht'
  obtain ⟨hi',hlo,_⟩:=Finset.mem_filter.mp hi
  exact ⟨i,by have :=Finset.mem_range.mp hi'; omega,hlo,he⟩

end YangEvenCuts
