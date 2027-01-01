import YangEvenCuts.WickOddFirst

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wick_sum_nonempty_split {G:Type*} [AddCommMonoid G] (F:Finset (WickLabel d)→G) :
    (∑ I∈(Finset.univ.erase (∅:Finset (WickLabel d))),F I)=
      (∑ t:WickLabel d,F {t})+∑ I∈(Finset.univ.filter (fun I:Finset (WickLabel d)=>2≤I.card)),F I := by
  classical
  let S:Finset (Finset (WickLabel d)):=Finset.univ.erase ∅
  have he:S.filter (fun I=>I.card=1)=Finset.univ.image (fun t:WickLabel d=>({t}:Finset (WickLabel d))) := by
    ext I
    simp only [S,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_image,true_and]
    constructor
    · rintro ⟨_,h⟩
      obtain ⟨t,ht⟩:=Finset.card_eq_one.mp h
      exact ⟨t,ht.symm⟩
    · rintro ⟨t,rfl⟩
      simp
  have hh:S.filter (fun I=>¬I.card=1)=Finset.univ.filter (fun I:Finset (WickLabel d)=>2≤I.card):=by
    ext I
    simp only [S,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,true_and]
    rw [←Finset.nonempty_iff_ne_empty,←Finset.card_pos]
    omega
  change (∑ I∈S,F I)=_
  rw [←Finset.sum_filter_add_sum_filter_not S (fun I=>I.card=1),he,hh,Finset.sum_image]
  intro x _ y _ e
  exact Finset.singleton_inj.mp e

noncomputable def wickOddHigh (b:ℝ) {a:ℕ} (v w:Form (d+d) a) : WickOp d :=
  (∑ I∈(Finset.univ.filter (fun I:Finset (WickLabel d)=>2≤I.card)),∑ K:Finset (WickLabel d),
    wickDoubleTerm b a (gradeEmbed w) (gradeEmbed v) I K)+
  (∑ I∈(Finset.univ.filter (fun I:Finset (WickLabel d)=>2≤I.card)),∑ K:Finset (WickLabel d),
    wickDoubleTerm b a (gradeEmbed v) (gradeEmbed w) I K)

theorem wickOdd_anticomm_first (b:ℝ) {a:ℕ} (v w:Form (d+d) a) (ha:Odd a)
    (hw:gradeEmbed w=wickSharp (gradeEmbed v)) :
    star (wickFock b (gradeEmbed v))*wickFock b (gradeEmbed v)+
    wickFock b (gradeEmbed v)*star (wickFock b (gradeEmbed v))=
      (∑ t:WickLabel d,wickFock b (wedgeFock
        (wickSharp (Reused.ann t (gradeEmbed v))) (Reused.ann t (gradeEmbed v))))+
      wickOddHigh b v w := by
  rw [←wickSharp_map,←hw,wickForward_nonempty,wickForward_nonempty,wick_sum_nonempty_split,wick_sum_nonempty_split]
  have h₀:=wickOdd_wedge_cancel w v ha b
  have h₁:=wickOdd_one_pair b v w ha hw
  calc
    _ = (wickFock b (wedgeFock (gradeEmbed w) (gradeEmbed v))+
          wickFock b (wedgeFock (gradeEmbed v) (gradeEmbed w)))+
        ((∑ t:WickLabel d,wickForwardTerm b w (gradeEmbed v) {t})+
          (∑ t:WickLabel d,wickForwardTerm b v (gradeEmbed w) {t}))+
        ((∑ I∈(Finset.univ.filter (fun I:Finset (WickLabel d)=>2≤I.card)),wickForwardTerm b w (gradeEmbed v) I)+
          (∑ I∈(Finset.univ.filter (fun I:Finset (WickLabel d)=>2≤I.card)),wickForwardTerm b v (gradeEmbed w) I)) := by abel
    _ = _ := by
      rw [h₀,zero_add,h₁,wickOddHigh]
      simp only [wickForwardTerm_double]

end
end YangEvenCuts
