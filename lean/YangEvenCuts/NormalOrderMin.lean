import YangEvenCuts.PhysicalOrderedAnn
import YangEvenCuts.ShuffleAlgebra

namespace YangEvenCuts
open scoped BigOperators
variable {d:ℕ}

/-- Ordered exterior creation and its adjoint in the actual Fock space. -/
noncomputable def normalAnn (I:Finset (Fin d)):EndOp (Reused.Fk (Fin d)):=physicalOrderedAnn I.sort
noncomputable def normalCre (I:Finset (Fin d)):EndOp (Reused.Fk (Fin d)):=star (normalAnn I)

theorem normalCre_apply (I:Finset (Fin d)) (x:Reused.Fk (Fin d)):
    normalCre I x=wedgeFock (fockDelta I) x:=by
  rw [normalCre,normalAnn,physicalOrderedAnn_star,physicalExteriorWord_sorted]

theorem normalAnn_empty : normalAnn (∅:Finset (Fin d))=1:=by simp [normalAnn,physicalOrderedAnn]

theorem normalCre_empty : normalCre (∅:Finset (Fin d))=1:=by rw [normalCre,normalAnn_empty,star_one]

theorem normalAnn_insert_min (a:Fin d) (I:Finset (Fin d)) (h:∀ i∈I,a < i):
    normalAnn (insert a I)=normalAnn I*Reused.ann a:=by
  unfold normalAnn
  have hs:(insert a I).sort (·≤·)=a::I.sort (·≤·):=Finset.sort_insert (·≤·) (fun i hi=>(h i hi).le) (fun ha=>lt_irrefl a (h a ha))
  rw [hs,physicalOrderedAnn]

theorem normalCre_insert_min (a:Fin d) (I:Finset (Fin d)) (h:∀ i∈I,a < i):
    normalCre (insert a I)=Reused.cre a*normalCre I:=by
  rw [normalCre,normalAnn_insert_min a I h,star_mul,Reused.star_ann,←normalCre]

theorem normalAnn_list_cross (a:Fin d) (L:List (Fin d)) (h:a∉L):
    physicalOrderedAnn L*Reused.cre a=(-1:ℂ)^L.length • (Reused.cre a*physicalOrderedAnn L):=by
  induction L with
  | nil => simp [physicalOrderedAnn]
  | cons b L ih =>
    have hb:b≠a:=fun he=>h (he ▸ List.mem_cons_self)
    have hl:a∉L:=fun ha=>h (List.mem_cons_of_mem _ ha)
    have H:=car_mixed_neg Reused.ann Reused.car_ann b a hb
    rw [Reused.star_ann] at H
    rw [physicalOrderedAnn,mul_assoc,H,mul_neg,←mul_assoc,ih hl,smul_mul_assoc,mul_assoc,List.length_cons,pow_succ,mul_smul]
    simp

theorem normalAnn_cross_cre (a:Fin d) (I:Finset (Fin d)) (h:a∉I):
    normalAnn I*Reused.cre a=(-1:ℂ)^I.card • (Reused.cre a*normalAnn I):=by
  have H:=normalAnn_list_cross a (I.sort (·≤·)) (by simpa using h)
  rw [Finset.length_sort] at H
  exact H

theorem normalAnn_cross_rev (a:Fin d) (I:Finset (Fin d)) (h:a∉I):
    Reused.ann a*normalCre I=(-1:ℂ)^I.card • (normalCre I*Reused.ann a):=by
  have H:=congrArg star (normalAnn_cross_cre a I h)
  simpa [normalCre,star_mul,star_smul,←Reused.star_ann] using H

theorem normalAnn_min_common (a:Fin d) (I J:Finset (Fin d)) (hi:∀ i∈I,a < i) (hj:∀ j∈J,a < j):
    normalAnn (insert a I)*normalCre (insert a J)=normalAnn I*normalCre J-
        (-1:ℂ)^(I.card+J.card) • (Reused.cre a*(normalAnn I*normalCre J)*Reused.ann a):=by
  have H:=Reused.car_ann (ι:=Fin d)
  have hcar:=H.car a a
  simp only [ite_true,Reused.star_ann] at hcar
  have hcar':Reused.ann a*Reused.cre a=1-Reused.cre a*Reused.ann a:=by
    exact eq_sub_of_add_eq hcar
  have hi':a∉I:=fun ha=>lt_irrefl a (hi a ha)
  have hj':a∉J:=fun ha=>lt_irrefl a (hj a ha)
  rw [normalAnn_insert_min a I hi,normalCre_insert_min a J hj]
  calc
    _=normalAnn I*(Reused.ann a*Reused.cre a)*normalCre J:=by noncomm_ring
    _=normalAnn I*normalCre J-(normalAnn I*Reused.cre a)*(Reused.ann a*normalCre J):=by rw [hcar']; noncomm_ring
    _=_:=by rw [normalAnn_cross_cre a I hi',normalAnn_cross_rev a J hj',smul_mul_assoc,mul_smul_comm,smul_smul,←pow_add]; congr 1

theorem normalAnn_min_left (a:Fin d) (I J:Finset (Fin d)) (hi:∀ i∈I,a < i) (hj:a∉J):
    normalAnn (insert a I)*normalCre J=(-1:ℂ)^J.card • ((normalAnn I*normalCre J)*Reused.ann a):=by
  rw [normalAnn_insert_min a I hi,mul_assoc,normalAnn_cross_rev a J hj,mul_smul_comm,←mul_assoc]

theorem normalAnn_min_right (a:Fin d) (I J:Finset (Fin d)) (hi:a∉I) (hj:∀ j∈J,a < j):
    normalAnn I*normalCre (insert a J)=(-1:ℂ)^I.card • (Reused.cre a*(normalAnn I*normalCre J)):=by
  rw [normalCre_insert_min a J hj,←mul_assoc,normalAnn_cross_cre a I hi,smul_mul_assoc,mul_assoc]

/-- Scalar sign of a retained residual pair of blocks and two shuffles. -/
noncomputable def normalTermSign (I J S:Finset (Fin d)):ℂ :=
  (-1:ℂ)^((I\S).card*(J\S).card)*shuffleSign S (I\S)*shuffleSign S (J\S)

noncomputable def normalTerm (I J S:Finset (Fin d)):EndOp (Reused.Fk (Fin d)):=
  normalTermSign I J S • (normalCre (J\S)*normalAnn (I\S))

theorem shuffleSign_singleton_min_l (a:Fin d) (S:Finset (Fin d)) (h:∀ i∈S,a < i):
    shuffleSign {a} S=1:=by
  unfold shuffleSign
  have he:(({a}:Finset (Fin d)).product S).filter (fun p=>p.2<p.1)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hm,hlt⟩:=Finset.mem_filter.mp hp
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp hm
    have h1':p.1=a:=Finset.mem_singleton.mp h1
    exact (not_lt_of_ge (h p.2 h2).le) (h1' ▸ hlt)
  rw [he,Finset.card_empty,pow_zero]

theorem shuffleSign_singleton_min_r (a:Fin d) (S:Finset (Fin d)) (h:∀ i∈S,a < i):
    shuffleSign S {a}=(-1:ℂ)^S.card:=by
  have hd:Disjoint S {a}:=Finset.disjoint_singleton_right.mpr (fun ha=>lt_irrefl a (h a ha))
  rw [shuffleSign_swap S {a} hd,shuffleSign_singleton_min_l a S h,Finset.card_singleton,mul_one,mul_one]

theorem normalTermSign_equal_degree (I J S:Finset (Fin d)) (h:I.card=J.card) (hi:S⊆I) (hj:S⊆J):
    normalTermSign I J S=(-1:ℂ)^(I.card-S.card)*shuffleSign S (I\S)*shuffleSign S (J\S):=by
  unfold normalTermSign
  rw [Finset.card_sdiff_of_subset hi,Finset.card_sdiff_of_subset hj,←h]
  have H:∀ k:ℕ,(-1:ℂ)^(k*k)=(-1:ℂ)^k:=by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k+1)*(k+1)=k*k+2*k+1 by ring,pow_add,pow_add,ih,show (-1:ℂ)^(2*k)=1 by rw [pow_mul]; norm_num]
      norm_num
      rw [pow_succ]; ring
  rw [H]

end YangEvenCuts
