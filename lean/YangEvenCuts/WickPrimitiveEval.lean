import YangEvenCuts.WickPrimitivePhase
import YangEvenCuts.RotationParticleGram

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d q j:ℕ}
attribute [local irreducible] wickFock gradeEmbed primitiveGramPower gaugeIdentify
set_option maxHeartbeats 500000

theorem wickPrimitive_gramPairing (f:Form d q) (hj:j≤q) (I K:DetIndex d j) :
    Inner.inner ℂ (physicalOrderedAnn I.val.sort (gradeEmbed f))
      (physicalOrderedAnn K.val.sort (gradeEmbed f))=primitiveGramPower f j (K.val,I.val):=by
  let f':Form d (j+(q-j)):=regrade (by omega) f
  have hf:gradeEmbed f'=gradeEmbed f:=gradeEmbed_regrade _ _
  rw [←hf,physicalOrderedAnn_partialContract,physicalOrderedAnn_partialContract,gradeEmbed_inner]
  rw [primitiveGramPower_at f j hj,remainingGram_eq_particleGram,regrade_trans]
  change (∑ L:DetIndex d (q-j),star (cutCoeff f' I L)*cutCoeff f' K L)=pureCutRDM f' K I
  unfold pureCutRDM
  apply Finset.sum_congr rfl
  intro L _
  ring

theorem wickPrimitive_gram_hermitian (f:Form d q) (hj:j≤q) (I K:DetIndex d j) :
    primitiveGramPower f j (K.val,I.val)=star (primitiveGramPower f j (I.val,K.val)):=by
  rw [←wickPrimitive_gramPairing f hj I K,←wickPrimitive_gramPairing f hj K I]
  exact (inner_conj_symm (𝕜:=ℂ) _ _).symm

theorem wickPrimitive_word_pairing (f:Form d q) (hj:j≤q) (I K:DetIndex d j) :
    Inner.inner ℂ (gradeEmbed f) (wickWord 0 (blockUnion I.val K.val).sort (gradeEmbed f))=
      wickReversePhase j*star (primitiveGramPower f j (I.val,K.val)):=by
  rw [wickWord_normal_block,normalBlock_inner,physicalOrderedAnn_reverse_phase,Finset.length_sort,K.property,LinearMap.smul_apply,inner_smul_right,
    wickPrimitive_gramPairing f hj,wickPrimitive_gram_hermitian f hj]

theorem wickPrimitive_eval (f:Form d q) (hj:j≤q) (M:CopyFock (Fin d)) (hM:MatrixLevel j M) :
    Inner.inner ℂ (gradeEmbed f) (wickFock 0 (gaugeIdentify d M) (gradeEmbed f))=
      (rotationGaugePhase j*wickReversePhase j)*Inner.inner ℂ (primitiveGramPower f j) M:=by
  classical
  rw [wickFock_apply,LinearMap.sum_apply,inner_sum,PiLp.inner_apply]
  simp only [LinearMap.smul_apply,inner_smul_right]
  let P:=Finset (Fin d)×Finset (Fin d)
  let G:=primitiveGramPower f j
  have he:(∑ U:Finset (Fin (d+d)),gaugeIdentify d M U*
      Inner.inner ℂ (gradeEmbed f) (wickWord 0 U.sort (gradeEmbed f)))=
      ∑ p:P,gaugeIdentify d M (blockUnion p.1 p.2)*
      Inner.inner ℂ (gradeEmbed f) (wickWord 0 (blockUnion p.1 p.2).sort (gradeEmbed f)):=by
    let F:Finset (Fin (d+d))→ℂ:=fun U=>gaugeIdentify d M U*
      Inner.inner ℂ (gradeEmbed f) (wickWord 0 U.sort (gradeEmbed f))
    let e:=blockSetEquiv d d
    change (∑ U,F U)=∑ p:P,F (e.symm p)
    exact Fintype.sum_equiv e F (fun p=>F (e.symm p)) (fun U=>congrArg F (e.symm_apply_apply U).symm)

  rw [he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨I,K⟩ _
  rw [gaugeIdentify_apply]
  change _=(rotationGaugePhase j*wickReversePhase j)*(M (I,K)*star (G (I,K)))
  by_cases h: I.card=j∧K.card=j
  · rw [h.1,wickPrimitive_word_pairing f hj (⟨I,h.1⟩:DetIndex d j) (⟨K,h.2⟩:DetIndex d j)]
    change rotationGaugePhase j*M (I,K)*(wickReversePhase j*star (G (I,K)))=_
    ring
  · rw [hM I K h,mul_zero,zero_mul,zero_mul,mul_zero]

end
end YangEvenCuts
