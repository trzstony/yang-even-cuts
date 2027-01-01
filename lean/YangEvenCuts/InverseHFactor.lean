import YangEvenCuts.InverseSignedFactor
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 450000
variable {d:ℕ}

theorem inverseH_conj_vec (w:ℝ) (f:Reused.Fk (Fin d)):
    complexContractionVec (fun _=>w) (conjFock f)=inverseH (dilationG w)⁻¹ (w/dilationG w) f:=by
  ext q
  obtain ⟨I,J⟩:=q
  rw [inverseH_swap_complex,complexContractionVec_coeff,complexContractionVec_coeff]
  rw [mul_comm (fockWeight (exchangeRootB (fun (_:Fin d)=>w)) I) (fockWeight (exchangeRootB (fun (_:Fin d)=>w)) J)]
  congr 1
  apply Finset.sum_congr rfl
  intro K hK
  unfold complexContractionTerm
  by_cases hI:Disjoint K I <;> by_cases hJ:Disjoint K J <;>
    simp [hI,hJ,inverse_conjFock_apply,removalPairSign_shuffle] <;> ring

noncomputable def inverseRowSign (x:CopyFock (Fin d)):CopyFock (Fin d):=
  WithLp.toLp 2 (fun p=>(-1:ℂ)^p.1.card*x p)

theorem inverseRowSign_apply (x:CopyFock (Fin d)) (I J:Finset (Fin d)):
    inverseRowSign x (I,J)=(-1:ℂ)^I.card*x (I,J):=rfl

theorem inverseRowSign_norm (x:CopyFock (Fin d)):‖inverseRowSign x‖=‖x‖:=by
  have hh:‖inverseRowSign x‖^2=‖x‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨I,J⟩:=q
    rw [inverseRowSign_apply,norm_mul,norm_pow]
    simp
  exact le_antisymm (le_of_sq_le_sq hh.le (norm_nonneg _)) (le_of_sq_le_sq hh.ge (norm_nonneg _))

theorem inverseRowSign_sub (x y:CopyFock (Fin d)):inverseRowSign x-inverseRowSign y=inverseRowSign (x-y):=by
  ext p
  obtain ⟨I,J⟩:=p
  simp only [PiLp.sub_apply,inverseRowSign_apply,mul_sub]

theorem inverseContraction_neg_row (w:ℝ) (f:Reused.Fk (Fin d)) (hf:InverseFixedParity 0 f):
    complexContractionVec (fun (_:Fin d)=> -w) (conjFock f)=
      inverseRowSign (complexContractionVec (fun _=>w) (conjFock f)):=by
  ext q
  obtain ⟨I,J⟩:=q
  rw [inverseRowSign_apply,complexContractionVec_coeff,complexContractionVec_coeff,exchangeRootB_neg]
  have hA:(exchangeA (fun (_:Fin d)=> -w))=(fun _=> -(w/dilationG w)):=by
    funext i; simp [exchangeA,dilationG,neg_div]
  have hw (K:Finset (Fin d)):fockWeight (exchangeA (fun _=> -w)) K=
    (-1:ℂ)^K.card*fockWeight (exchangeA (fun _=>w)) K:=by
    rw [hA]
    simp only [fockWeight,Complex.ofReal_neg,Finset.prod_neg,exchangeA]
  rw [show (-1:ℂ)^I.card*(fockWeight (exchangeRootB (fun (_:Fin d)=>w)) I*
    fockWeight (exchangeRootB (fun (_:Fin d)=>w)) J*∑ K,complexContractionTerm (fun _=>w) (conjFock f) K I J)=
    fockWeight (exchangeRootB (fun (_:Fin d)=>w)) I*fockWeight (exchangeRootB (fun (_:Fin d)=>w)) J*
      ((-1:ℂ)^I.card*∑ K,complexContractionTerm (fun _=>w) (conjFock f) K I J) by ring]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K hK
  unfold complexContractionTerm
  split_ifs with h
  · by_cases hpar:Even ((K∪I).card)
    · have he:Even (K.card+I.card):=by rwa [←Finset.card_union_of_disjoint h.1]
      have hsign:=even_sub_count_sign (K.card+I.card) K.card I.card he rfl
      rw [hw,hsign]
      ring
    · have hz:f (K∪I)=0:=hf _ (by rw [Nat.even_iff] at hpar; simpa using hpar)
      simp [inverse_conjFock_apply,hz]
  · simp

theorem inverseContraction_neg_H (w:ℝ) (f:Reused.Fk (Fin d)) (hf:InverseFixedParity 0 f):
    complexContractionVec (fun (_:Fin d)=> -w) (conjFock f)=
      inverseRowSign (inverseH (dilationG w)⁻¹ (w/dilationG w) f):=by
  rw [inverseContraction_neg_row w f hf,inverseH_conj_vec]

end YangEvenCuts
