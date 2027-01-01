import YangEvenCuts.WickBilinear

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem sort_filter_eq_sort_subset (S I:Finset (WickLabel d)) (h:I⊆S) :
    (S.sort.filter (·∈I))=I.sort := by
  classical
  let L := S.sort.filter (·∈I)
  have hn:L.Nodup:=(Finset.sort_nodup _ _).filter _
  have hp:L.Pairwise (·≤·):=(Finset.pairwise_sort S (·≤·)).filter _
  have hset:L.toFinset=I:=by
    ext a
    simp [L, Finset.mem_sort, h]
  have hh: L.toFinset.sort=L:=(List.toFinset_sort (·≤·) hn).mpr hp
  rw [hset] at hh
  exact hh.symm

theorem sort_filter_complement_length (S I:Finset (WickLabel d)) (h:I⊆S) :
    (S.sort.filter (·∉I)).length=S.card-I.card := by
  have hh:=wick_filter_length I S.sort
  rw [sort_filter_eq_sort_subset S I h,Finset.length_sort,Finset.length_sort] at hh
  omega

theorem wickOrderedAnn_missing_delta (A:List (WickLabel d)) (S:Finset (WickLabel d)) (a:WickLabel d)
    (ha:a∈A) (h:a∉S) : wickOrderedAnn A (fockDelta S)=0 := by
  induction A generalizing S with
  | nil => simp at ha
  | cons c A ih =>
    rw [wickOrderedAnn_cons_apply,fockDelta_ann]
    by_cases hc:c∈S
    · rw [if_pos hc,map_smul]
      rcases List.mem_cons.mp ha with e|ha
      · subst c; exact (h hc).elim
      · rw [ih (S.erase c) ha (fun hh=>h (Finset.mem_of_mem_erase hh)),smul_zero]
    · rw [if_neg hc,map_zero]

theorem wickOrderedAnn_not_subset (S I:Finset (WickLabel d)) (h:¬I⊆S) :
    wickOrderedAnn I.sort (fockDelta S)=0 := by
  classical
  have hh:∃ a∈I,a∉S:=by simpa [Finset.subset_iff] using h
  obtain ⟨a,ha,hS⟩:=hh
  exact wickOrderedAnn_missing_delta _ _ a (by simpa using ha) hS

theorem wickSubsetTerm_sorted (s:ℂ) (b:ℝ) (B:WickBilinear d) (S T I:Finset (WickLabel d)) (h:I⊆S) :
    wickSubsetTerm s b (fun X Y=>B (wickExteriorWord X) (wickExteriorWord Y)) S.sort I T.sort =
      (s^I.card * (-1:ℂ)^(I.card*(S.card-I.card)+I.card.choose 2) *
        wickDeleteWeight b I.sort) •
          B (wickOrderedAnn I.sort (fockDelta S))
            (wickOrderedAnn (I.sort.map (wickPartner d)) (fockDelta T)) := by
  rw [wickSubsetTerm_bilinear s b B (S.sort (·≤·)) (T.sort (·≤·)) I (Finset.sort_nodup _ _)]
  rw [sort_filter_complement_length S I h,sort_filter_eq_sort_subset S I h,Finset.length_sort]
  simp only [wickExteriorWord_sorted]

end
end YangEvenCuts
