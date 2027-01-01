import YangEvenCuts.WickSharp
import YangEvenCuts.WickAnnPermutation
import YangEvenCuts.WickGradeLoss

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickExteriorWord_perm_sign (L R:List (WickLabel d)) (h:L.Perm R) :
    ∃ σ:ℂ, (σ=1∨σ= -1) ∧ wickExteriorWord L=σ • wickExteriorWord R := by
  obtain ⟨σ,hs,he⟩:=wickOrderedAnn_perm_sign L R h
  have hh:=congrArg (fun T:EndOp (Reused.Fk (WickLabel d))=>star T (fockDelta ∅)) he
  rw [star_smul,LinearMap.smul_apply,wickOrderedAnn_star,wickOrderedAnn_star,
    wedgeFock_vacuum_right,wedgeFock_vacuum_right] at hh
  exact ⟨σ,hs,by rcases hs with rfl|rfl <;> simpa using hh⟩

theorem wickExteriorWord_as_delta (L:List (WickLabel d)) (hn:L.Nodup) :
    ∃ σ:ℂ, (σ=1∨σ= -1) ∧ wickExteriorWord L=σ • fockDelta L.toFinset := by
  have hp:=((Finset.sort_perm_toList L.toFinset (·≤·)).trans (List.toFinset_toList hn)).symm
  obtain ⟨σ,hs,he⟩:=wickExteriorWord_perm_sign L L.toFinset.sort hp
  rw [wickExteriorWord_sorted] at he
  exact ⟨σ,hs,he⟩

theorem wickSharp_delta (S:Finset (WickLabel d)) :
    wickSharp (fockDelta S)=wickExteriorWord (wickSharpWord S.sort) := by
  classical
  rw [wickSharp,Finset.sum_eq_single S]
  · simp [fockDelta_apply,wickSharpWord,List.map_reverse]
  · intro T _ h; simp [fockDelta_apply,h]
  · simp

theorem wickSharpWord_toFinset (L:List (WickLabel d)) :
    (wickSharpWord L).toFinset=L.toFinset.map (wickPartnerEquiv d).toEmbedding := by
  classical
  ext i
  simp [wickSharpWord,List.mem_map,wickPartnerEquiv]
  constructor
  · rintro ⟨a,ha,rfl⟩
    simpa [wickPartner_involutive] using ha
  · intro h
    exact ⟨wickPartner d i,h,wickPartner_involutive i⟩

theorem wickSharp_delta_basis (S:Finset (WickLabel d)) :
    ∃ σ:ℂ, (σ=1∨σ= -1) ∧
      wickSharp (fockDelta S)=σ • fockDelta (S.map (wickPartnerEquiv d).toEmbedding) := by
  have hn:(wickSharpWord (S.sort (·≤·))).Nodup:=by
    rw [wickSharpWord,List.nodup_reverse]
    exact (Finset.sort_nodup _ _).map (wickPartnerEquiv d).injective
  obtain ⟨σ,hs,he⟩:=wickExteriorWord_as_delta _ hn
  rw [wickSharp_delta,he,wickSharpWord_toFinset]
  have hh:(S.sort (·≤·)).toFinset=S:=by ext i; simp
  rw [hh]
  exact ⟨σ,hs,rfl⟩

theorem wickSharp_add (v u:Reused.Fk (WickLabel d)) :
    wickSharp (v+u)=wickSharp v+wickSharp u := by
  simp [wickSharp,PiLp.add_apply,star_add,add_smul,Finset.sum_add_distrib]

theorem wickSharp_smul (z:ℂ) (v:Reused.Fk (WickLabel d)) :
    wickSharp (z • v)=star z • wickSharp v := by
  simp [wickSharp,PiLp.smul_apply,smul_eq_mul,star_mul,Finset.smul_sum,smul_smul,mul_comm]

theorem wickSharp_sum {ι:Type*} (S:Finset ι) (v:ι→Reused.Fk (WickLabel d)) :
    wickSharp (∑ i∈S,v i)=∑ i∈S,wickSharp (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [wickSharp]
  | insert a S ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,wickSharp_add,ih]

end
end YangEvenCuts
