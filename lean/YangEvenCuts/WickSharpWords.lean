import YangEvenCuts.WickSharpGrade

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickExteriorWord_swap_head (a c:WickLabel d) (L:List (WickLabel d)) :
    wickExteriorWord (a::c::L)= -wickExteriorWord (c::a::L) := by
  simp only [wickExteriorWord_cons]
  have h:=congrArg (fun T:EndOp (Reused.Fk (WickLabel d))=>star T (wickExteriorWord L)) (wickAnn_anti c a)
  simpa only [star_mul,Reused.star_ann,mul_apply_eq_comp,star_neg,LinearMap.neg_apply] using h

theorem wickSharpWord_append (L R:List (WickLabel d)) :
    wickSharpWord (L++R)=wickSharpWord R++wickSharpWord L := by
  simp [wickSharpWord]

theorem wickExteriorWord_perm_both (L R:List (WickLabel d)) (h:L.Perm R) :
    ∃ σ:ℂ, (σ=1∨σ= -1) ∧ wickExteriorWord L=σ • wickExteriorWord R ∧
      wickExteriorWord (wickSharpWord L)=σ • wickExteriorWord (wickSharpWord R) := by
  induction h with
  | nil => exact ⟨1,Or.inl rfl,by simp,by simp⟩
  | cons a h ih =>
    obtain ⟨σ,hs,he,hf⟩:=ih
    refine ⟨σ,hs,?_,?_⟩
    · rw [wickExteriorWord_cons,wickExteriorWord_cons,he,map_smul]
    · rw [wickSharpWord_cons,wickSharpWord_cons,wickExteriorWord_append,wickExteriorWord_append,hf,wedgeFock_smul_left]
  | swap a c L =>
    refine ⟨-1,Or.inr rfl,?_,?_⟩
    · rw [neg_one_smul]
      exact wickExteriorWord_swap_head c a L
    · simp only [wickSharpWord_cons,List.append_assoc]
      change wickExteriorWord (wickSharpWord L ++ [wickPartner d a,wickPartner d c]) =
        (-1:ℂ) • wickExteriorWord (wickSharpWord L ++ [wickPartner d c,wickPartner d a])
      rw [wickExteriorWord_append,wickExteriorWord_append,wickExteriorWord_swap_head (wickPartner d a) (wickPartner d c) [],
        ←neg_one_smul ℂ (wickExteriorWord [wickPartner d c,wickPartner d a]),wedgeFock_smul_right]
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨σ,hs,he,hf⟩:=ih₁
    obtain ⟨τ,ht,hg,hh⟩:=ih₂
    refine ⟨σ*τ,?_,by rw [he,hg,smul_smul],by rw [hf,hh,smul_smul]⟩
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num

theorem wickSharp_exteriorWord (L:List (WickLabel d)) (hn:L.Nodup) :
    wickSharp (wickExteriorWord L)=wickExteriorWord (wickSharpWord L) := by
  have hp:=((Finset.sort_perm_toList L.toFinset (·≤·)).trans (List.toFinset_toList hn)).symm
  obtain ⟨σ,hs,he,hf⟩:=wickExteriorWord_perm_both L (L.toFinset.sort (·≤·)) hp
  rw [he,wickExteriorWord_sorted,wickSharp_smul,wickSharp_delta,hf]
  rcases hs with rfl|rfl <;> simp

end
end YangEvenCuts
