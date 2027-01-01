import YangEvenCuts.WickDifferentialAux

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickCommLinear (B:WickOp d) : WickOp d→ₗ[ℂ] WickOp d where
  toFun X:=wickComm B X
  map_add' X Y:=wickComm_add B X Y
  map_smul' c X:=by simpa using wickComm_smul B X c

noncomputable def wickDifferentialError (b:ℝ) (B:WickOp d) (M:Matrix (WickLabel d) (WickLabel d) ℂ) :
    Reused.Fk (WickLabel d)→ₗ[ℂ] WickOp d :=
  (wickCommLinear B).comp (wickFock b)-(wickFock b).comp (wickAuxDerivative b M)

theorem wickDifferentialError_apply (b:ℝ) (B:WickOp d) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (x:Reused.Fk (WickLabel d)) :
    wickDifferentialError b B M x=wickComm B (wickFock b x)-wickFock b (wickAuxDerivative b M x):=rfl

theorem wickComm_sub (B X Y:WickOp d) : wickComm B (X-Y)=wickComm B X-wickComm B Y:=map_sub (wickCommLinear B) X Y

theorem wickFock_cre_sum (b:ℝ) (f:WickLabel d→ℂ) (x:Reused.Fk (WickLabel d)) :
    wickFock b (∑ s,f s • Reused.cre s x)=
      wickLetterLinear f * wickFock b x-
      ∑ s,(f s*wickD b s (wickPartner d s)) • wickFock b (Reused.ann (wickPartner d s) x) := by
  simp only [map_sum,map_smul,wickFock_cre,smul_sub,smul_smul,Finset.sum_sub_distrib,wickLetterLinear,Finset.sum_mul,smul_mul_assoc]

set_option maxHeartbeats 1000000 in
theorem wickDifferentialError_cre (b:ℝ) (B:WickOp d) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (hM:∀ t,wickComm B (wickLetter d t)=wickLetterLinear (fun s=>M s t))
    (a:WickLabel d) (x:Reused.Fk (WickLabel d)) :
    wickDifferentialError b B M (Reused.cre a x)=
      wickLetter d a*wickDifferentialError b B M x-
      wickD b a (wickPartner d a) • wickDifferentialError b B M (Reused.ann (wickPartner d a) x) := by
  have hs:∀ i j,wickDprime b M j i= -wickDprime b M i j:=fun i j=>
    eq_neg_of_add_eq_zero_left (wickDprime_skew b B M hM j i)
  simp only [wickDifferentialError_apply]
  rw [wickFock_cre,wickComm_sub,wickComm_mul,wickComm_smul,hM,
    wickAuxDerivative_cre b M hs,wickAuxDerivative_ann, map_add,map_add,map_sub,
    wickFock_cre b a (wickAuxDerivative b M x),wickFock_cre_sum]
  simp only [map_sum,map_smul]
  rw [wickDprime_contraction]
  simp only [mul_sub,smul_sub]
  abel

theorem wickDifferentialError_vacuum (b:ℝ) (B:WickOp d) (M:Matrix (WickLabel d) (WickLabel d) ℂ) :
    wickDifferentialError b B M (fockDelta ∅)=0 := by
  rw [wickDifferentialError_apply,wickFock_delta,wickAuxDerivative_vacuum,map_zero,wickComm]
  simp [wickWord_nil]

theorem wickDifferentialError_word (b:ℝ) (B:WickOp d) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (hM:∀ t,wickComm B (wickLetter d t)=wickLetterLinear (fun s=>M s t)) (L:List (WickLabel d)) :
    wickDifferentialError b B M (wickExteriorWord L)=0 := by
  have hh:∀ n:ℕ,∀ L:List (WickLabel d),L.length=n→wickDifferentialError b B M (wickExteriorWord L)=0:=by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L hn
      cases L with
      | nil=>rw [wickExteriorWord_nil,wickDifferentialError_vacuum]
      | cons a L =>
        rw [wickExteriorWord_cons,wickDifferentialError_cre b B M hM]
        have hlen:L.length<n:=by simp at hn; omega
        rw [ih L.length hlen L rfl,mul_zero,←map_smul,←auxDelete_ann,auxDelete_sum,map_sum]
        have hz:(∑ j:Fin L.length,wickDifferentialError b B M (((-1:ℂ)^j.val*wickD b a (L.get j)) • wickExteriorWord (L.eraseIdx j.val)))=0:=by
          apply Finset.sum_eq_zero
          intro j _
          rw [map_smul,ih _ (by have h:=List.length_eraseIdx_le L j.val; omega) _ rfl,smul_zero]
        rw [hz,sub_zero]
  exact hh L.length L rfl

theorem wickDifferential_exact (b:ℝ) (B:WickOp d) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (hM:∀ t,wickComm B (wickLetter d t)=wickLetterLinear (fun s=>M s t)) (x:Reused.Fk (WickLabel d)) :
    wickComm B (wickFock b x)=wickFock b (physicalOneBody M x)+wickFock b (physicalSkewLower (wickDprime b M) x) := by
  have he:wickDifferentialError b B M x=0:=by
    rw [←fockDelta_span x,map_sum]
    apply Finset.sum_eq_zero
    intro S _
    rw [map_smul,←wickExteriorWord_sorted S,wickDifferentialError_word b B M hM,smul_zero]
  rw [wickDifferentialError_apply,wickAuxDerivative,LinearMap.add_apply,map_add,sub_eq_zero] at he
  exact he

end
end YangEvenCuts
