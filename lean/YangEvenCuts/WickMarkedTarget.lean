import YangEvenCuts.WickMarkedResidualValid

namespace YangEvenCuts
section
variable {F κ:Type*} [Fintype κ] [DecidableEq κ]
local notation "s" => Fintype.card κ

noncomputable def wickOrderedTokens (b:Bool) (e:Equiv.Perm (Fin s)) : List (WickMarkedToken F κ) :=
  List.ofFn (fun k=>Sum.inr ((Fintype.equivFin κ).symm (e k),b))

theorem wickOrderedTokens_nodup (b:Bool) (e:Equiv.Perm (Fin s)) :
    (wickOrderedTokens (F:=F) b e).Nodup := by
  unfold wickOrderedTokens
  apply List.nodup_ofFn_ofInjective
  intro i j h
  exact e.injective ((Fintype.equivFin κ).symm.injective (congrArg Prod.fst (Sum.inr.inj h)))

theorem wickOrderedTokens_mem (b:Bool) (e:Equiv.Perm (Fin s)) (x:WickMarkedToken F κ) :
    x∈wickOrderedTokens b e ↔ ∃ i:κ,x=Sum.inr (i,b) := by
  unfold wickOrderedTokens
  constructor
  · intro h
    obtain ⟨k,rfl⟩:=List.mem_ofFn.mp h
    exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    apply List.mem_ofFn.mpr
    exact ⟨e.symm ((Fintype.equivFin κ) i),by simp⟩

noncomputable def wickSortedTarget (L:List (WickMarkedToken F κ))
    (e e':Equiv.Perm (Fin s)) : List (WickMarkedToken F κ) :=
  (wickOrderedTokens false e).reverse++L.filter wickTokenFixed++wickOrderedTokens true e'

theorem wickSortedTarget_filter (L:List (WickMarkedToken F κ)) (e e':Equiv.Perm (Fin s)) :
    (wickSortedTarget L e e').filter wickTokenFixed=L.filter wickTokenFixed := by
  have hzero (b:Bool) (u:Equiv.Perm (Fin s)) :
      (wickOrderedTokens (F:=F) b u).filter wickTokenFixed=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have hh:=List.mem_filter.mp hx
    obtain ⟨i,rfl⟩:=(wickOrderedTokens_mem b u x).mp hh.1
    simp [wickTokenFixed] at hh
  unfold wickSortedTarget
  simp [List.filter_append,List.filter_reverse,hzero,List.filter_filter]

theorem wickSortedTarget_nodup (L:List (WickMarkedToken F κ)) (hL:WickTokenValid L)
    (e e':Equiv.Perm (Fin s)) : (wickSortedTarget L e e').Nodup := by
  have hleft:((wickOrderedTokens (F:=F) false e).reverse).Nodup:=
    by simpa only [List.nodup_reverse] using (wickOrderedTokens_nodup (F:=F) false e)
  have hright: (wickOrderedTokens (F:=F) true e').Nodup:=wickOrderedTokens_nodup true e'
  have hfixed:(L.filter wickTokenFixed).Nodup:=hL.1.filter _
  unfold wickSortedTarget
  rw [List.nodup_append,List.nodup_append]
  refine ⟨⟨hleft,hfixed,?_⟩,hright,?_⟩
  · intro a ha b hb h
    obtain ⟨i,rfl⟩:=(wickOrderedTokens_mem false e a).mp (List.mem_reverse.mp ha)
    subst b
    have hh:=List.mem_filter.mp hb
    simp [wickTokenFixed] at hh
  · intro a ha b hb he
    obtain ⟨i,rfl⟩:=(wickOrderedTokens_mem true e' b).mp hb
    subst a
    rcases List.mem_append.mp ha with hh|hh
    · obtain ⟨j,hj⟩:=(wickOrderedTokens_mem false e _).mp (List.mem_reverse.mp hh)
      simp at hj
    · have ht:=List.mem_filter.mp hh
      simp [wickTokenFixed] at ht

theorem wickSortedTarget_perm (L:List (WickMarkedToken F κ)) (hL:WickTokenValid L)
    (e e':Equiv.Perm (Fin s)) : L.Perm (wickSortedTarget L e e') := by
  apply (List.perm_ext_iff_of_nodup hL.1 (wickSortedTarget_nodup L hL e e')).mpr
  intro x
  cases x with
  | inl i=>
    unfold wickSortedTarget
    simp only [List.mem_append,List.mem_reverse,wickOrderedTokens_mem,List.mem_filter,wickTokenFixed]
    simp
  | inr p=>
    rcases p with ⟨i,b⟩
    cases b <;> simp [wickSortedTarget,wickOrderedTokens_mem,wickTokenFixed,hL.2]

end
end YangEvenCuts
