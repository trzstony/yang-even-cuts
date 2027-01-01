import YangEvenCuts.PrimitiveGramExpansion

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem primitiveLevel_span (j:ℕ) (x:CopyFock (Fin d)) (hx:MatrixLevel j x) :
    ∃ v:ℕ→CopyFock (Fin d),
      (∀ i≤j,MatrixLevel i (v i) ∧ primitiveC d (v i)=0) ∧
      x=∑ i∈Finset.range (j+1),(primitiveU d^(j-i)) (v i) := by
  induction j generalizing x with
  | zero =>
    refine ⟨fun _=>x,?_,?_⟩
    · intro i hi
      have he:i=0:=by omega
      subst i
      exact ⟨hx,primitiveC_zero_level x hx⟩
    · rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_self,pow_zero,one_apply_eq_self]
  | succ j ih =>
    obtain ⟨y,hy,he⟩:=primitive_level_split x j hx
    obtain ⟨u,hu,hs⟩:=ih y hy
    let v:=fun i=>if i=j+1 then primitiveProjection d (j+1) x else u i
    refine ⟨v,?_,?_⟩
    · intro i hi
      by_cases e:i=j+1
      · subst i; simpa [v] using primitiveProjection_mem x (j+1)
      · simpa [v,e] using hu i (by omega)
    · rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,one_apply_eq_self]
      have htop:v (j+1)=primitiveProjection d (j+1) x:=by simp [v]
      rw [htop]
      calc
        x=(primitiveProjection d (j+1)) x+primitiveU d y:=he
        _ = _ := by
          rw [hs,map_sum,add_comm (primitiveProjection d (j+1) x)]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          have hle:i≤j:=by have :=Finset.mem_range.mp hi; omega
          rw [show v i=u i by simp [v,show i≠j+1 by omega],
            show j+1-i=j-i+1 by omega,pow_succ',mul_apply_eq_comp]

end
end YangEvenCuts
