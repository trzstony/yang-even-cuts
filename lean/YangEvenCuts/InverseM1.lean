import YangEvenCuts.InverseMExpansion
import YangEvenCuts.PhysicalOrderedAnn
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem inverseMinor_ann_pair (f:Reused.Fk (Fin d)) (K I J:Finset (Fin d))
    (h:Even (I.card+J.card)):
    star (inverseMinor f K I)*inverseMinor f K J=
      star (physicalOrderedAnn I.sort f K)*physicalOrderedAnn J.sort f K:=by
  rw [physicalOrderedAnn_delta_coeff,physicalOrderedAnn_delta_coeff]
  unfold inverseMinor
  by_cases hI:Disjoint K I <;> by_cases hJ:Disjoint K J
  · rw [if_pos hI,if_pos hJ,if_pos hI.symm,if_pos hJ.symm]
    rw [shuffleSign_swap K I hI,shuffleSign_swap K J hJ,Finset.union_comm K I,Finset.union_comm K J]
    simp only [star_mul,star_pow,star_neg,star_one]
    have he:(-1:ℂ)^(K.card*I.card)*(-1:ℂ)^(K.card*J.card)=1:=by
      rw [←pow_add,←Nat.mul_add]
      exact inverse_neg_pow_even _ (h.mul_left _)
    calc
      _=((-1:ℂ)^(K.card*I.card)*(-1:ℂ)^(K.card*J.card))*
          (star (shuffleSign I K*f (I∪K))*(shuffleSign J K*f (J∪K))):=by simp only [star_mul]; ring
      _=_:=by rw [he,one_mul] <;> simp only [star_mul] <;> ring
  · simp [hI,hJ,show ¬Disjoint J K from fun hh=>hJ hh.symm]
  · simp [hI,hJ,show ¬Disjoint I K from fun hh=>hI hh.symm]
  · simp [hI,hJ,show ¬Disjoint I K from fun hh=>hI hh.symm]

theorem inverseM_inner_entries (f:Reused.Fk (Fin d)) (j:ℕ) (I J:Finset (Fin d)) (h:I.card+J.card=2*j):
    inverseM j f (I,J)=⟪physicalOrderedAnn I.sort f,physicalOrderedAnn J.sort f⟫_ℂ:=by
  rw [inverseM_apply,if_pos h,inverseH_coeff,PiLp.inner_apply]
  simp only [Real.sqrt_one,Complex.ofReal_one,one_pow,one_mul]
  apply Finset.sum_congr rfl
  intro K hK
  rw [inverseMinor_ann_pair f K I J (show Even (I.card+J.card) from ⟨j,by omega⟩),RCLike.inner_apply]
  rw [starRingEnd_apply,mul_comm]

theorem inverseM1_single (f:Reused.Fk (Fin d)) (i j:Fin d):
    inverseM 1 f ({i},{j})=⟪Reused.ann i f,Reused.ann j f⟫_ℂ:=by
  rw [inverseM_inner_entries f 1 _ _ (by simp),Finset.sort_singleton,Finset.sort_singleton]
  simp [physicalOrderedAnn]

theorem inverseM1_pair_empty (f:Reused.Fk (Fin d)) (I:Finset (Fin d)) (hI:I.card=2):
    inverseM 1 f (I,∅)=⟪physicalOrderedAnn I.sort f,f⟫_ℂ:=by
  rw [inverseM_inner_entries f 1 _ _ (by simpa using hI),Finset.sort_empty]
  simp [physicalOrderedAnn]

theorem inverseM1_empty_pair (f:Reused.Fk (Fin d)) (I:Finset (Fin d)) (hI:I.card=2):
    inverseM 1 f (∅,I)=⟪f,physicalOrderedAnn I.sort f⟫_ℂ:=by
  rw [inverseM_inner_entries f 1 _ _ (by simpa using hI),Finset.sort_empty]
  simp [physicalOrderedAnn]

theorem inverseM1_diagonal_norm (f:Reused.Fk (Fin d))
    (hp:∀ I:Finset (Fin d),I.card=2→⟪physicalOrderedAnn I.sort f,f⟫_ℂ=0)
    (hg:∀ i j:Fin d,i≠j→⟪Reused.ann i f,Reused.ann j f⟫_ℂ=0):
    ‖inverseM 1 f‖^2=∑ i:Fin d,‖Reused.ann i f‖^4:=by
  classical
  let E:Fin d ↪ (Finset (Fin d)×Finset (Fin d)) :=
    ⟨fun i=>({i},{i}),fun i j h=>by have hh:=congrArg Prod.fst h; simpa using hh⟩
  rw [EuclideanSpace.norm_sq_eq]
  have hsub:(Finset.univ.map E)⊆(Finset.univ:Finset (Finset (Fin d)×Finset (Fin d))):=Finset.subset_univ _
  rw [←Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i hi
    change ‖inverseM 1 f ({i},{i})‖^2=_
    rw [inverseM1_single,inner_self_eq_norm_sq_to_K,norm_pow]
    change (‖((‖Reused.ann i f‖:ℝ):ℂ)‖^2)^2=_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    ring
  · intro q hq hnot
    obtain ⟨I,J⟩:=q
    have hz:inverseM 1 f (I,J)=0:=by
      by_cases h:I.card+J.card=2
      · by_cases hI:I.card=0
        · have hJ:J.card=2:=by omega
          rw [Finset.card_eq_zero.mp hI,inverseM1_empty_pair f J hJ,←inner_conj_symm,hp J hJ]
          simp
        · by_cases hJ:J.card=0
          · have hI':I.card=2:=by omega
            rw [Finset.card_eq_zero.mp hJ,inverseM1_pair_empty f I hI',hp I hI']
          · have hi:I.card=1:=by omega
            have hj:J.card=1:=by omega
            obtain ⟨i,hi⟩:=Finset.card_eq_one.mp hi
            obtain ⟨j,hj⟩:=Finset.card_eq_one.mp hj
            rw [hi,hj,inverseM1_single]
            apply hg
            intro he
            apply hnot
            subst j
            exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,by change ({i},{i})=(I,J); rw [hi,hj]⟩
      · rw [inverseM_apply,if_neg (by omega)]
    rw [hz,norm_zero,zero_pow (by decide)]
end YangEvenCuts
