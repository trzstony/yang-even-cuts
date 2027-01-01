import YangEvenCuts.WickAlternation

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

/-- Move one distinguished letter through any list, retaining the
prefix and suffix. -/
theorem wickWord_move (b:ℝ) (a:WickLabel d) (P L R:List (WickLabel d)) :
    wickWord b (P++L++a::R)=(-1:ℂ)^L.length • wickWord b (P++a::L++R) := by
  induction L generalizing P with
  | nil => simp
  | cons c L ih =>
    have h₁:=ih (P++[c])
    simp only [List.append_assoc,List.singleton_append] at h₁
    simp only [List.cons_append] at h₁
    have h₂:=wickWord_swap b c a P (L++R)
    simp only [List.append_assoc,List.cons_append] at h₂ ⊢
    rw [h₁,h₂,List.length_cons,pow_succ,mul_neg,mul_one,neg_smul,smul_neg]

theorem wickWord_move_last (b:ℝ) (a:WickLabel d) (L:List (WickLabel d)) :
    wickWord b (L++[a])=(-1:ℂ)^L.length • wickWord b (a::L) := by
  simpa using wickWord_move b a [] L []

theorem wickWord_duplicate_zero (b:ℝ) (a:WickLabel d) (P L R:List (WickLabel d)) :
    wickWord b (P++a::L++a::R)=0 := by
  have h:=wickWord_move b a (P++[a]) L R
  simp only [List.append_assoc,List.singleton_append] at h
  have he: P++(a::a::L++R)=P++a::a::(L++R):=by simp [List.cons_append]
  rw [he,wickWord_adjacent_repeat b a P (L++R),smul_zero] at h
  simpa only [List.append_assoc,List.cons_append] using h

theorem wickWord_nonNodup_zero (b:ℝ) (L:List (WickLabel d)) (h:¬L.Nodup) :
    wickWord b L=0 := by
  classical
  have hh:∀ (L:List (WickLabel d)),¬L.Nodup→
    ∃ a P M R,L=P++a::M++a::R:=by
    intro L h
    induction L with
    | nil => simp at h
    | cons c L ih =>
      by_cases hc:c∈L
      · obtain ⟨P,R,rfl⟩:=List.append_of_mem hc
        exact ⟨c,[],P,R,rfl⟩
      · have hn:¬L.Nodup:=fun he=>h (List.nodup_cons.mpr ⟨hc,he⟩)
        obtain ⟨a,P,M,R,he⟩:=ih hn
        exact ⟨a,c::P,M,R,by simp only [he,List.cons_append,List.append_assoc]⟩
  obtain ⟨a,P,M,R,he⟩:=hh L h
  rw [he]
  exact wickWord_duplicate_zero b a P M R

end
end YangEvenCuts
