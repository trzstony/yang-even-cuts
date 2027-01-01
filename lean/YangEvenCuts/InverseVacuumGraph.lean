import YangEvenCuts.InverseOddGroup
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def inverseGraphAnn (A:InverseCLM n) (v:Fin (2*n)→ℂ):MajoranaOp (2*n):=
  A.toLinearMap*(inverseOddOp v 0)*star A.toLinearMap

theorem inverseGraphAnn_sum (A:InverseCLM n) (v:Fin (2*n)→ℂ):
    inverseGraphAnn A v=∑ i,v i • (A.toLinearMap*Reused.ann i*star A.toLinearMap):=by
  simp only [inverseGraphAnn,inverseOddOp,Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc]

noncomputable def inverseGraphProjection (A:InverseCLM n):(Fin (2*n)→ℂ)→ₗ[ℂ](Fin (2*n)→ℂ) where
  toFun v i:=inverseGraphAnn A v (fockDelta {i}) ∅
  map_add' v w:=by
    funext i
    simp only [Pi.add_apply,inverseGraphAnn_sum,add_smul,Finset.sum_add_distrib,LinearMap.add_apply,PiLp.add_apply]
  map_smul' c v:=by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,inverseGraphAnn_sum,←smul_smul,←Finset.smul_sum,LinearMap.smul_apply,PiLp.smul_apply,RingHom.id_apply]

theorem inverseGraphProjection_apply (A:InverseCLM n) (v:Fin (2*n)→ℂ) (i:Fin (2*n)):
    inverseGraphProjection A v i=inverseGraphAnn A v (fockDelta {i}) ∅:=rfl

theorem inverseGraphAnn_odd (A:InverseCLM n) (hA:A∈inverseOperatorGroup n) (v:Fin (2*n)→ℂ):
    inverseGraphAnn A v∈inverseOddSpan (2*n):=by
  have H:=inverseOddGroup_conj A hA (LinearMap.toContinuousLinearMap (inverseOddOp v 0))
    ((inverseOddCLM_iff _).2 (inverseOddOp_mem v 0))
  rw [inverseOddCLM_iff] at H
  change A.toLinearMap*inverseOddOp v 0*(star A).toLinearMap∈inverseOddSpan (2*n) at H
  rw [inverseCLM_star_toLinearMap] at H
  exact H

theorem inverseGroup_lin_unitary (A:InverseCLM n) (hA:A∈inverseOperatorGroup n):
    star A.toLinearMap*A.toLinearMap=1 ∧ A.toLinearMap*star A.toLinearMap=1:=by
  obtain ⟨h1,h2⟩:=inverseOperatorGroup_unitary A hA
  have h1':(star A).toLinearMap*A.toLinearMap=1:=congrArg ContinuousLinearMap.toLinearMap h1
  have h2':A.toLinearMap*(star A).toLinearMap=1:=congrArg ContinuousLinearMap.toLinearMap h2
  rw [inverseCLM_star_toLinearMap] at h1' h2'
  exact ⟨h1',h2'⟩

theorem inverseGraphAnn_vacuum (A:InverseCLM n) (hA:A∈inverseOperatorGroup n) (v:Fin (2*n)→ℂ):
    inverseGraphAnn A v (A (fockDelta ∅))=0:=by
  have H:star A.toLinearMap (A (fockDelta ∅))=fockDelta ∅:=by
    change (star A.toLinearMap*A.toLinearMap) (fockDelta ∅)=_
    rw [(inverseGroup_lin_unitary A hA).1,one_apply_eq_self]
  rw [inverseGraphAnn,mul_apply_eq_comp,mul_apply_eq_comp,H]
  simp only [inverseOddOp,Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero,LinearMap.sum_apply,LinearMap.smul_apply,fockDelta_ann,Finset.notMem_empty,if_false,smul_zero,Finset.sum_const_zero,map_zero]

theorem inverseGraphProjection_injective (A:InverseCLM n) (hA:A∈inverseOperatorGroup n) (h0:A (fockDelta ∅) ∅≠0):
    Function.Injective (inverseGraphProjection A):=by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro v hv
  have hv0:inverseGraphProjection A v=0:=LinearMap.mem_ker.mp hv
  obtain ⟨a,c,hrepr⟩:=inverseOdd_repr _ (inverseGraphAnn_odd A hA v)
  have ha:a=0:=by
    funext i
    rw [←inverseOddOp_ann_extract a c i,hrepr]
    exact congrFun hv0 i
  subst a
  have hc:c=0:=inverseOddOp_cre_only_annihilator c (A (fockDelta ∅)) h0 (by rw [hrepr]; exact inverseGraphAnn_vacuum A hA v)
  subst c
  have hz:inverseGraphAnn A v=0:=by rw [←hrepr]; simp [inverseOddOp]
  obtain ⟨hl,hr⟩:=inverseGroup_lin_unitary A hA
  have hvv:inverseOddOp v 0=0:=by
    calc
      _=star A.toLinearMap*(inverseGraphAnn A v)*A.toLinearMap:=by
        unfold inverseGraphAnn
        symm
        calc
          _=(star A.toLinearMap*A.toLinearMap)*(inverseOddOp v 0)*(star A.toLinearMap*A.toLinearMap):=by noncomm_ring
          _=_:=by rw [hl,one_mul,mul_one]
      _=_:=by rw [hz,mul_zero,zero_mul]
  have hzero:v=0:=by
    funext i
    rw [←inverseOddOp_ann_extract v 0 i,hvv]
    rfl
  exact hzero

theorem inverseVacuum_graph (A:InverseCLM n) (hA:A∈inverseOperatorGroup n) (h0:A (fockDelta ∅) ∅≠0):
    ∃ K:Fin (2*n)→Fin (2*n)→ℂ,∀ i,
      (Reused.ann i+∑ j,K i j • Reused.cre j) (A (fockDelta ∅))=0:=by
  have hs:=LinearMap.injective_iff_surjective.mp (inverseGraphProjection_injective A hA h0)
  have h (i:Fin (2*n)):∃ c:Fin (2*n)→ℂ,
      (Reused.ann i+∑ j,c j • Reused.cre j) (A (fockDelta ∅))=0:=by
    obtain ⟨v,hv⟩:=hs (fun j=>if j=i then 1 else 0)
    obtain ⟨a,c,hrepr⟩:=inverseOdd_repr _ (inverseGraphAnn_odd A hA v)
    have ha:a=(fun j=>if j=i then 1 else 0):=by
      funext j
      rw [←inverseOddOp_ann_extract a c j,hrepr]
      exact congrFun hv j
    subst a
    refine ⟨c,?_⟩
    have H:=inverseGraphAnn_vacuum A hA v
    rw [←hrepr,inverseOddOp] at H
    simp only [ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true,one_smul] at H
    exact H
  choose K hK using h
  exact ⟨K,hK⟩

end YangEvenCuts
