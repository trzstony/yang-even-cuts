import YangEvenCuts.WickEulerCS
import YangEvenCuts.WickBaseSharp

namespace YangEvenCuts
open scoped BigOperators
section
variable {d a:ℕ}
attribute [local irreducible] wickFock gradeEmbed

theorem wickDoubleAnn_same (t:WickLabel d) (x:Reused.Fk (WickLabel d)) :
    Reused.ann t (Reused.ann t x)=0 := by
  ext S
  rw [Reused.ann_apply]
  split_ifs with h
  · rfl
  · rw [Reused.ann_apply,if_pos (Finset.mem_insert_self _ _),mul_zero]
    rfl

theorem wickDoubleAnn_swap_norm (b:ℝ) (ξ:Reused.Fk (Fin d)) (v:Reused.Fk (WickLabel d)) (s t:WickLabel d) :
    ‖wickFock b (Reused.ann s (Reused.ann t v)) ξ‖^2=
    ‖wickFock b (Reused.ann t (Reused.ann s v)) ξ‖^2 := by
  have hh:=congrArg (fun A:EndOp (Reused.Fk (WickLabel d))=>A v) (wickAnn_anti s t)
  simp only [mul_apply_eq_comp,LinearMap.neg_apply] at hh
  rw [hh,map_neg,LinearMap.neg_apply,norm_neg]

theorem wickDoubleAnn_pair (b:ℝ) (ξ:Reused.Fk (Fin d)) (v:Form (d+d) (2+a)) :
    (∑ t:WickLabel d,∑ s:WickLabel d,‖wickFock b (Reused.ann s (Reused.ann t (gradeEmbed v))) ξ‖^2)=
    2*(∑ I:DetIndex (d+d) 2,‖wickFock b (gradeEmbed (partialContract v I)) ξ‖^2) := by
  classical
  let P:=WickLabel d×WickLabel d
  let f:P→ℝ:=fun p=>‖wickFock b (Reused.ann p.2 (Reused.ann p.1 (gradeEmbed v))) ξ‖^2
  let S:Finset P:=Finset.univ.filter (fun p=>p.1<p.2)
  let R:Finset P:=Finset.univ.filter (fun p=>p.2<p.1)
  have hz:∀ p:P,p.1=p.2→f p=0:=by
    intro p hp
    unfold f
    rw [hp,wickDoubleAnn_same,map_zero,LinearMap.zero_apply,norm_zero,zero_pow (by norm_num : 2≠0)]
  have hs:Disjoint S R:=by
    rw [Finset.disjoint_left]
    intro p hp hr
    have h1: p.1<p.2:=(Finset.mem_filter.mp hp).2
    have h2: p.2<p.1:=(Finset.mem_filter.mp hr).2
    exact (lt_asymm h1 h2)
  have hsum:(∑ p:P,f p)=(∑ p∈S,f p)+(∑ p∈R,f p):=by
    rw [←Finset.sum_union hs]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    apply hz
    by_contra h
    rcases lt_or_gt_of_ne h with hlt|hgt
    · exact hp (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩)))
    · exact hp (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgt⟩)))
  have heq:(∑ p∈R,f p)=(∑ p∈S,f p):=by
    apply Finset.sum_bij (fun p _=>(p.2,p.1))
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
    · intro p _ p' _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      exact ⟨(p.2,p.1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩,rfl⟩
    · intro p hp
      exact wickDoubleAnn_swap_norm b ξ (gradeEmbed v) p.2 p.1
  have hpair:(∑ p∈S,f p)=∑ I:DetIndex (d+d) 2,‖wickFock b (gradeEmbed (partialContract v I)) ξ‖^2:=by
    apply Finset.sum_bij (fun p hp=>(⟨{p.1,p.2},Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hp).2)⟩:DetIndex (d+d) 2))
    · intro p hp
      simp
    · intro p hp p' hp' h
      have h1: p.1<p.2:=(Finset.mem_filter.mp hp).2
      have h2: p'.1<p'.2:=(Finset.mem_filter.mp hp').2
      have hh:=congrArg Subtype.val h
      have he:=congrArg (fun X:Finset (WickLabel d)=>X.sort) hh
      rw [pair_sort_lt p.1 p.2 h1,pair_sort_lt p'.1 p'.2 h2] at he
      simp at he
      exact Prod.ext he.1 he.2
    · intro I hi
      obtain ⟨s,t,hst,hI⟩:=Finset.card_eq_two.mp I.property
      rcases lt_or_gt_of_ne hst with hlt|hgt
      · exact ⟨(s,t),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩,Subtype.ext hI.symm⟩
      · refine ⟨(t,s),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgt⟩,Subtype.ext ?_⟩
        change ({t,s}:Finset (WickLabel d))=I.val
        rw [hI,Finset.pair_comm]
    · intro p hp
      let I:DetIndex (d+d) 2:=⟨{p.1,p.2},Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hp).2)⟩
      have hh:=wickOrderedAnn_partialContract I v
      have ht:I.val.sort=[p.1,p.2]:=pair_sort_lt _ _ (Finset.mem_filter.mp hp).2
      rw [ht] at hh
      simp only [wickOrderedAnn,one_mul,mul_apply_eq_comp] at hh
      unfold f
      rw [hh]
  rw [←Fintype.sum_prod_type (f:=f),hsum,heq,hpair]
  ring

end
end YangEvenCuts
