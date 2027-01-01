import YangEvenCuts.InverseMixedReturn
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem inverse_shuffleSign_real (I J:Finset (Fin d)):star (shuffleSign I J)=shuffleSign I J:=by simp only [shuffleSign,star_pow,star_neg,star_one]

noncomputable def inverseMinor (f:Reused.Fk (Fin d)) (K I:Finset (Fin d)):ℂ:=
  if Disjoint K I then shuffleSign K I*f (K∪I) else 0

noncomputable def inverseH (σ τ:ℝ) (f:Reused.Fk (Fin d)):CopyFock (Fin d):=
  WithLp.toLp 2 (fun p=>
    ((Real.sqrt σ:ℂ)^(p.1.card+p.2.card))*∑ K:Finset (Fin d),(τ:ℂ)^K.card*
      star (inverseMinor f K p.1)*inverseMinor f K p.2)

theorem inverseH_coeff (σ τ:ℝ) (f:Reused.Fk (Fin d)) (I J:Finset (Fin d)):
    inverseH σ τ f (I,J)=((Real.sqrt σ:ℂ)^(I.card+J.card))*
     ∑ K:Finset (Fin d),(τ:ℂ)^K.card*star (inverseMinor f K I)*inverseMinor f K J:=rfl

theorem inverseH_swap_complex (w:ℝ) (f:Reused.Fk (Fin d)) (I J:Finset (Fin d)):
    inverseH (dilationG w)⁻¹ (w/dilationG w) f (I,J)=
      complexContractionVec (fun _=>w) f (J,I):=by
  rw [inverseH_coeff,complexContractionVec_coeff]
  have hA (K:Finset (Fin d)):fockWeight (exchangeA (fun _=>w)) K=((w/dilationG w:ℝ):ℂ)^K.card:=by
    simp [exchangeA,fockWeight,Finset.prod_const,div_pow]
  have hB (K:Finset (Fin d)):fockWeight (exchangeRootB (fun _=>w)) K=(Real.sqrt (dilationG w)⁻¹:ℂ)^K.card:=by
    simp [exchangeRootB,exchangeB,fockWeight,Finset.prod_const]
  rw [hB,hB,pow_add,show (Real.sqrt (dilationG w)⁻¹:ℂ)^I.card*(Real.sqrt (dilationG w)⁻¹:ℂ)^J.card=
    (Real.sqrt (dilationG w)⁻¹:ℂ)^J.card*(Real.sqrt (dilationG w)⁻¹:ℂ)^I.card by ring]
  congr 1
  apply Finset.sum_congr rfl
  intro K hK
  unfold inverseMinor complexContractionTerm
  rw [hA,removalPairSign_shuffle]
  by_cases hI:Disjoint K I <;> by_cases hJ:Disjoint K J <;>
    simp [hI,hJ,star_mul,inverse_shuffleSign_real] <;> ring

theorem inverseH_inner (w:ℝ) (f g:Reused.Fk (Fin d)):
    ⟪inverseH (dilationG w)⁻¹ (w/dilationG w) f,inverseH (dilationG w)⁻¹ (w/dilationG w) g⟫_ℂ=
      ⟪complexContractionVec (fun _=>w) f,complexContractionVec (fun _=>w) g⟫_ℂ:=by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  let E:Finset (Fin d)×Finset (Fin d) ≃ Finset (Fin d)×Finset (Fin d):=Equiv.prodComm _ _
  apply Fintype.sum_equiv E
  intro q
  obtain ⟨I,J⟩:=q
  simp only [RCLike.inner_apply,inverseH_swap_complex]
  rfl

theorem inverseH_physical_return (w:ℝ) (f g:Reused.Fk (Fin d)) (e:ℕ) (hf:InverseFixedParity e f):
    ⟪inverseH (dilationG w)⁻¹ (w/dilationG w) f,inverseH (dilationG w)⁻¹ (w/dilationG w) g⟫_ℂ=
      ⟪blockTensor f g,physicalRotationWeighted (fun _=>w) Finset.univ (blockTensor f g)⟫_ℂ:=by
  rw [inverseH_inner,inverse_mixed_return_physical _ f g e hf]

end YangEvenCuts
