import YangEvenCuts.MajoranaWords
import Mathlib.LinearAlgebra.Matrix.Trace

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem sort_filter_ne_length (S:Finset (Fin (d+d))) (i:Fin (d+d)) :
    ((S.sort (·≤·)).filter (·≠i)).length=(S.erase i).card := by
  rw [← List.toFinset_card_of_nodup ((S.sort_nodup (·≤·)).filter _),List.toFinset_filter,Finset.sort_toFinset]
  congr 1
  ext j
  simp [and_comm]

theorem majoranaMonomial_conj (S:Finset (Fin (d+d))) (i:Fin (d+d)) :
    majorana d i*majoranaMonomial S*majorana d i=(-1:ℂ)^(S.erase i).card • majoranaMonomial S := by
  unfold majoranaMonomial
  rw [majoranaWord_move,sort_filter_ne_length,smul_mul_assoc,mul_assoc,majorana_sq,mul_one]

theorem majoranaMonomial_star_conj (S:Finset (Fin (d+d))) (i:Fin (d+d)) :
    majorana d i*star (majoranaMonomial S)*majorana d i=(-1:ℂ)^(S.erase i).card • star (majoranaMonomial S) := by
  have h:=congrArg star (majoranaMonomial_conj S i)
  simpa only [star_mul,majorana_star,star_smul,star_pow,star_neg,star_one,mul_assoc] using h

theorem majorana_characters_separate (S T:Finset (Fin (d+d))) (hne:S≠T) :
    ∃ i:Fin (d+d),Odd ((S.erase i).card+(T.erase i).card) := by
  classical
  by_cases he:Even (S.card+T.card)
  · have hdiff:∃ i:Fin (d+d),¬(i∈S↔i∈T):=by
      by_contra! hh
      exact hne (Finset.ext hh)
    obtain ⟨i,hi⟩:=hdiff
    refine ⟨i,?_⟩
    obtain ⟨n,hn⟩:=he
    by_cases hS:i∈S <;> by_cases hT:i∈T
    · simp [hS,hT] at hi
    · rw [Finset.card_erase_of_mem hS,Finset.erase_eq_of_notMem hT]
      have hp:=Finset.card_pos.mpr ⟨i,hS⟩
      exact ⟨n-1,by omega⟩
    · rw [Finset.erase_eq_of_notMem hS,Finset.card_erase_of_mem hT]
      have hp:=Finset.card_pos.mpr ⟨i,hT⟩
      exact ⟨n-1,by omega⟩
    · simp [hS,hT] at hi
  · have hsame:∃ i:Fin (d+d),(i∈S↔i∈T):=by
      by_contra! hh
      have hdis:Disjoint S T:=Finset.disjoint_left.mpr (fun i hS hT=>by rcases hh i with h|h; exact h.2 hT; exact h.1 hS)
      have hcover:S∪T=Finset.univ:=by
        ext i
        simp only [Finset.mem_union,Finset.mem_univ,iff_true]
        by_contra! hn
        rcases hh i with h|h; exact hn.1 h.1; exact hn.2 h.2
      have hcard:S.card+T.card=d+d:=by
        rw [← Finset.card_union_of_disjoint hdis,hcover,Finset.card_univ,Fintype.card_fin]
      exact he ⟨d,hcard⟩
    obtain ⟨i,hi⟩:=hsame
    have ho:Odd (S.card+T.card):=Nat.not_even_iff_odd.mp he
    obtain ⟨n,hn⟩:=ho
    refine ⟨i,?_⟩
    by_cases hS:i∈S
    · have hT:=hi.mp hS
      rw [Finset.card_erase_of_mem hS,Finset.card_erase_of_mem hT]
      have hp:=Finset.card_pos.mpr ⟨i,hS⟩
      have hp':=Finset.card_pos.mpr ⟨i,hT⟩
      exact ⟨n-1,by omega⟩
    · have hT:i∉T:=fun h=>hS (hi.mpr h)
      rw [Finset.erase_eq_of_notMem hS,Finset.erase_eq_of_notMem hT]
      exact ⟨n,hn⟩

theorem majoranaMonomial_pair_conj_neg (S T:Finset (Fin (d+d))) (i:Fin (d+d))
    (ho:Odd ((S.erase i).card+(T.erase i).card)) :
    majorana d i*(star (majoranaMonomial S)*majoranaMonomial T)*majorana d i=
      -(star (majoranaMonomial S)*majoranaMonomial T) := by
  calc
    _ = (majorana d i*star (majoranaMonomial S)*majorana d i)*
      (majorana d i*majoranaMonomial T*majorana d i) := by
        rw [show (majorana d i*star (majoranaMonomial S)*majorana d i)*
          (majorana d i*majoranaMonomial T*majorana d i)=
          majorana d i*star (majoranaMonomial S)*(majorana d i*majorana d i)*majoranaMonomial T*majorana d i by noncomm_ring,
          majorana_sq, mul_one, mul_assoc]
        noncomm_ring
    _ = _ := by
      rw [majoranaMonomial_star_conj,majoranaMonomial_conj,smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,ho.neg_one_pow,neg_one_smul]

noncomputable def majoranaTrace (A:MajoranaOp d) : ℂ := Matrix.trace (coordMatrix A)

theorem majoranaTrace_conj (A:MajoranaOp d) (i:Fin (d+d)) :
    majoranaTrace (majorana d i*A*majorana d i)=majoranaTrace A := by
  unfold majoranaTrace
  rw [coordMatrix_mul,coordMatrix_mul,Matrix.trace_mul_comm,← mul_assoc,← coordMatrix_mul,majorana_sq,coordMatrix_one,one_mul]

theorem majoranaTrace_orthogonal (S T:Finset (Fin (d+d))) (hne:S≠T) :
    majoranaTrace (star (majoranaMonomial S)*majoranaMonomial T)=0 := by
  obtain ⟨i,hi⟩:=majorana_characters_separate S T hne
  have h:=majoranaTrace_conj (star (majoranaMonomial S)*majoranaMonomial T) i
  rw [majoranaMonomial_pair_conj_neg S T i hi] at h
  unfold majoranaTrace at h ⊢
  have he (A:MajoranaOp d):coordMatrix (-A)=-coordMatrix A:=by
    rw [← neg_one_smul ℂ A,coordMatrix_smul,neg_one_smul]
  rw [he,Matrix.trace_neg] at h
  linear_combination h / (-2:ℂ)

theorem majoranaTrace_diagonal (S:Finset (Fin (d+d))) :
    majoranaTrace (star (majoranaMonomial S)*majoranaMonomial S)=(2:ℂ)^d := by
  rw [majoranaMonomial_unitary,majoranaTrace,coordMatrix_one,Matrix.trace_one]
  simp [Fintype.card_finset]

end
end YangEvenCuts
