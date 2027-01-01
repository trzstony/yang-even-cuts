import YangEvenCuts.WickCovarianceExp

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickOmega_vacuum : wickOmega d (fockDelta ∅)=0 := by
  rw [wickOmega,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [wickOmegaPair,mul_apply_eq_comp,fockDelta_ann]
  simp

theorem wickCov_vacuum (b:ℝ) : wickCovExp b d (fockDelta ∅)=fockDelta ∅ := by
  obtain ⟨N,hN⟩:=wickCov_nilpotent (d:=d) b
  have hN':((-(b:ℂ)) • wickOmega d)^(N+1)=0:=by rw [pow_succ,hN,zero_mul]
  rw [wickCovExp,IsNilpotent.exp_eq_sum hN',LinearMap.sum_apply,Finset.sum_range_succ']
  have hz (i:ℕ):(((-(b:ℂ)) • wickOmega d)^(i+1)) (fockDelta ∅)=0:=by
    rw [pow_succ,mul_apply_eq_comp,LinearMap.smul_apply,wickOmega_vacuum,smul_zero,map_zero]
  simp only [LinearMap.smul_apply,hz,smul_zero,Finset.sum_const_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,pow_zero,one_apply_eq_self,zero_add]

theorem wickCovMap_vacuum (b:ℝ) : wickCovMap (d:=d) b (fockDelta ∅)=1 := by
  rw [wickCovMap_apply,wickCov_vacuum,wickFock_delta]
  simp [wickWord_nil]

theorem wickCovMap_word (b:ℝ) (L:List (WickLabel d)) :
    wickCovMap b (wickExteriorWord L)=wickWord b L := by
  have hh:∀ n:ℕ,∀ L:List (WickLabel d),L.length=n→wickCovMap b (wickExteriorWord L)=wickWord b L:=by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L hn
      cases L with
      | nil=>rw [wickExteriorWord_nil,wickCovMap_vacuum,wickWord_nil]
      | cons a L =>
        rw [wickExteriorWord_cons,wickCovMap_cre,wickWord_cons_contract]
        have hlen:L.length<n:=by simp at hn; omega
        rw [ih L.length hlen L rfl]
        congr 1
        rw [←map_smul,←auxDelete_ann,auxDelete_sum,map_sum]
        unfold wickListContract
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul,ih _ (by have h:=List.length_eraseIdx_le L j.val; omega) _ rfl]
  exact hh L.length L rfl

theorem wickCovariance_exp (b:ℝ) (v:Reused.Fk (WickLabel d)) :
    wickFock b v=wickFock 0 (wickCovExp b d v) := by
  change _=wickCovMap b v
  rw [←fockDelta_span v,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [map_smul,map_smul,wickFock_delta,←wickExteriorWord_sorted S,wickCovMap_word]

end
end YangEvenCuts
