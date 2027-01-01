import YangEvenCuts.NormalOrderMin
namespace YangEvenCuts
open scoped BigOperators
variable {d:ℕ}

theorem normalTerm_contract_min (a:Fin d) (I J S:Finset (Fin d)) (hi:∀ i∈I,a < i) (hj:∀ j∈J,a < j)
    (hs:S⊆I) :
    normalTerm (insert a I) (insert a J) (insert a S)=normalTerm I J S:=by
  classical
  have hai:a∉I:=fun ha=>lt_irrefl a (hi a ha)
  have haj:a∉J:=fun ha=>lt_irrefl a (hj a ha)
  have has:a∉S:=fun ha=>hai (hs ha)
  have hI:(insert a I)\(insert a S)=I\S:=by
    ext x
    by_cases hx:x=a
    · subst x; simp [hai,has]
    · simp [hx]
  have hJ:(insert a J)\(insert a S)=J\S:=by
    ext x
    by_cases hx:x=a
    · subst x; simp [haj,has]
    · simp [hx]
  unfold normalTerm normalTermSign
  rw [hI,hJ]
  have H(K:Finset (Fin d)) (hK:∀ i∈K,a < i):shuffleSign (insert a S) K=shuffleSign S K:=by
    rw [←Finset.singleton_union,shuffleSign_union_left _ _ _ (Finset.disjoint_singleton_left.mpr has),shuffleSign_singleton_min_l a K hK,one_mul]
  rw [H (I\S) (fun i hi' => hi i (Finset.mem_sdiff.mp hi').1),
      H (J\S) (fun i hj' => hj i (Finset.mem_sdiff.mp hj').1)]

end YangEvenCuts
