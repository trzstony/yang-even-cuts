import YangEvenCuts.PhysicalAnnMass
import YangEvenCuts.WickNormalOrder
import YangEvenCuts.BlockSetEquiv

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem blockUnion_sort (I K:Finset (Fin d)) :
    (blockUnion I K).sort=(I.sort.map (Fin.castAdd d))++(K.sort.map (Fin.natAdd d)) := by
  classical
  let P:=I.sort.map (Fin.castAdd d)
  let R:=K.sort.map (Fin.natAdd d)
  have hP:P.Pairwise (·≤·):=by
    apply List.pairwise_map.mpr
    exact (Finset.pairwise_sort I (·≤·)).imp (fun h=>h)
  have hR:R.Pairwise (·≤·):=by
    apply List.pairwise_map.mpr
    exact (Finset.pairwise_sort K (·≤·)).imp (fun h=>Nat.add_le_add_left h _)
  have hp (x:Fin (d+d)) (hx:x∈P) : x.val<d := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    exact i.isLt
  have hr (x:Fin (d+d)) (hx:x∈R) : d≤x.val := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    simp
  have hn:(P++R).Nodup:=by
    rw [List.nodup_append]
    refine ⟨(Finset.sort_nodup _ _).map (Fin.castAddEmb d).injective,
      (Finset.sort_nodup _ _).map (Fin.natAddEmb d).injective,?_⟩
    intro x hx y hy e
    subst y
    exact (not_lt_of_ge (hr x hy)) (hp x hx)
  have hpair:(P++R).Pairwise (·≤·):=by
    rw [List.pairwise_append]
    exact ⟨hP,hR,fun x hx y hy=>le_of_lt ((hp x hx).trans_le (hr y hy))⟩
  have he:(P++R).toFinset=blockUnion I K:=by
    ext x
    simp [P,R,blockUnion,List.mem_map,Finset.mem_map]
  have hh:((P++R).toFinset.sort (·≤·))=P++R:=(List.toFinset_sort (·≤·) hn).mpr hpair
  rw [he] at hh
  exact hh

theorem physicalOrderedAnn_reverse (L:List (Fin d)) :
    physicalOrderedAnn L.reverse=(L.map (Reused.ann (ι:=Fin d))).prod := by
  induction L with
  | nil=>rfl
  | cons a L ih =>
    rw [List.reverse_cons,physicalOrderedAnn_append,ih,physicalOrderedAnn,physicalOrderedAnn,one_mul,List.map_cons,List.prod_cons]

theorem physicalOrderedAnn_star_prod (L:List (Fin d)) :
    star (physicalOrderedAnn L)=(L.map (Reused.cre (ι:=Fin d))).prod := by
  induction L with
  | nil => simp [physicalOrderedAnn]
  | cons a L ih =>
    rw [physicalOrderedAnn,star_mul,Reused.star_ann,ih,List.map_cons,List.prod_cons]

noncomputable def normalBlockOp (I K:Finset (Fin d)) : WickOp d :=
  star (physicalOrderedAnn I.sort)*physicalOrderedAnn K.sort.reverse

theorem wickWord_normal_block (I K:Finset (Fin d)) :
    wickWord 0 (blockUnion I K).sort=normalBlockOp I K := by
  rw [blockUnion_sort,wickWord_normal_zero,normalBlockOp,physicalOrderedAnn_reverse,physicalOrderedAnn_star_prod]

theorem normalBlock_inner (I K:Finset (Fin d)) (η ξ:Reused.Fk (Fin d)) :
    Inner.inner ℂ η (normalBlockOp I K ξ)=
      Inner.inner ℂ (physicalOrderedAnn I.sort η) (physicalOrderedAnn K.sort.reverse ξ) := by
  rw [normalBlockOp,mul_apply_eq_comp,LinearMap.star_eq_adjoint,←LinearMap.adjoint_inner_left,LinearMap.adjoint_adjoint]

theorem physicalOrderedAnn_reverse_norm (K:Finset (Fin d)) (v:Reused.Fk (Fin d)) :
    ‖physicalOrderedAnn K.sort.reverse v‖=‖physicalOrderedAnn K.sort v‖ :=
  physicalOrderedAnn_perm_norm _ _ (List.reverse_perm _) v

end
end YangEvenCuts
