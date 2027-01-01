import YangEvenCuts.WickFock
import YangEvenCuts.WickContractionAppend

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickListContract_missing (b:ℝ) (a:WickLabel d) (F:List (WickLabel d)→WickOp d)
    (L:List (WickLabel d)) (h:wickPartner d a∉L) :
    wickListContract b a F L=0 := by
  induction L generalizing F with
  | nil => exact wickListContract_nil b a F
  | cons c L ih =>
    rw [wickListContract_cons,wickD_partner_support b a c (by
      intro e; exact h (e ▸ List.mem_cons_self)),zero_smul,ih _ (fun hL=>h (List.mem_cons_of_mem _ hL)),sub_zero]

theorem wickListContract_unique (b:ℝ) (a:WickLabel d) (F:List (WickLabel d)→WickOp d)
    (P R:List (WickLabel d)) (hp:wickPartner d a∉P) (hr:wickPartner d a∉R) :
    wickListContract b a F (P++wickPartner d a::R)=
      ((-1:ℂ)^P.length*wickD b a (wickPartner d a)) • F (P++R) := by
  rw [wickListContract_append,wickListContract_missing _ _ _ _ hp,zero_add,
    wickListContract_cons,wickListContract_missing _ _ _ _ hr,sub_zero,smul_smul]

theorem sort_insert_split (a:Fin d) (S:Finset (Fin d)) (ha:a∉S) :
    (insert a S).sort=(S.filter (·<a)).sort++a::(S.filter (a<·)).sort := by
  classical
  let P := (S.filter (·<a)).sort
  let R := (S.filter (a<·)).sort
  have hp (x:Fin d) (hx:x∈P) : x<a := (show x∈S ∧ x<a from by simpa [P] using hx).2
  have hr (x:Fin d) (hx:x∈R) : a<x := (show x∈S ∧ a<x from by simpa [R] using hx).2
  have hP:P.Pairwise (·≤·):=Finset.pairwise_sort _ _
  have hR:R.Pairwise (·≤·):=Finset.pairwise_sort _ _
  have hnP:P.Nodup:=Finset.sort_nodup _ _
  have hnR:R.Nodup:=Finset.sort_nodup _ _
  have hN:(P++a::R).Nodup:=by
    rw [List.nodup_append,List.nodup_cons]
    refine ⟨hnP,⟨fun h=>lt_irrefl _ (hr a h),hnR⟩,?_⟩
    intro x hx y hy e
    subst y
    rcases List.mem_cons.mp hy with rfl|hy
    · exact lt_irrefl _ (hp x hx)
    · exact lt_asymm (hp x hx) (hr x hy)
  have hpair:(P++a::R).Pairwise (·≤·):=by
    rw [List.pairwise_append,List.pairwise_cons]
    refine ⟨hP,⟨fun x hx=>(hr x hx).le,hR⟩,?_⟩
    intro x hx y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact (hp x hx).le
    · exact ((hp x hx).trans (hr y hy)).le
  have hset:(P++a::R).toFinset=insert a S:=by
    ext x
    simp only [List.mem_toFinset,List.mem_append,List.mem_cons,Finset.mem_insert]
    change (x∈(S.filter (·<a)).sort ∨ x=a ∨ x∈(S.filter (a<·)).sort) ↔ _
    simp only [Finset.mem_sort,Finset.mem_filter]
    constructor
    · rintro (⟨hx,_⟩|rfl|⟨hx,_⟩)
      · exact Or.inr hx
      · exact Or.inl rfl
      · exact Or.inr hx
    · rintro (rfl|hx)
      · exact Or.inr (Or.inl rfl)
      · rcases lt_trichotomy x a with h|rfl|h
        · exact Or.inl ⟨hx,h⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hx,h⟩)
  change (insert a S).sort=P++a::R
  rw [←hset]
  exact (List.toFinset_sort (·≤·) hN).mpr hpair

theorem sort_split_missing (a:Fin d) (S:Finset (Fin d)) (ha:a∉S) :
    S.sort=(S.filter (·<a)).sort++(S.filter (a<·)).sort := by
  classical
  let P := (S.filter (·<a)).sort
  let R := (S.filter (a<·)).sort
  have hp (x:Fin d) (hx:x∈P) : x<a := (show x∈S ∧ x<a from by simpa [P] using hx).2
  have hr (x:Fin d) (hx:x∈R) : a<x := (show x∈S ∧ a<x from by simpa [R] using hx).2
  have hn:(P++R).Nodup:=by
    rw [List.nodup_append]
    exact ⟨Finset.sort_nodup _ _,Finset.sort_nodup _ _,fun x hx y hy e=>by subst y; exact lt_asymm (hp x hx) (hr x hy)⟩
  have hpair:(P++R).Pairwise (·≤·):=by
    rw [List.pairwise_append]
    exact ⟨Finset.pairwise_sort _ _,Finset.pairwise_sort _ _,fun x hx y hy=>((hp x hx).trans (hr y hy)).le⟩
  have hset:(P++R).toFinset=S:=by
    ext x
    simp only [List.mem_toFinset,List.mem_append]
    change (x∈(S.filter (·<a)).sort ∨ x∈(S.filter (a<·)).sort) ↔ _
    simp only [Finset.mem_sort,Finset.mem_filter]
    constructor
    · rintro (⟨hx,_⟩|⟨hx,_⟩) <;> exact hx
    · intro hx
      rcases lt_trichotomy x a with h|rfl|h
      · exact Or.inl ⟨hx,h⟩
      · exact (ha hx).elim
      · exact Or.inr ⟨hx,h⟩
  change S.sort=P++R
  rw [←hset]
  exact (List.toFinset_sort (·≤·) hn).mpr hpair

end
end YangEvenCuts
