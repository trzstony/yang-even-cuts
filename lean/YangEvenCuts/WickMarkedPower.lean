import YangEvenCuts.WickMarkedJensen
import YangEvenCuts.WickMarkedTokens

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {d s:ℕ}

def wickPairTokenWord (s:ℕ) : List (WickMarkedToken Empty (Fin s)) :=
  (List.ofFn (fun i:Fin s=>[Sum.inr (i,false),Sum.inr (i,true)])).flatten

theorem wickPairTokenWord_length (s:ℕ) :
    (wickPairTokenWord s).length=2*s := by
  unfold wickPairTokenWord
  rw [List.length_flatten]
  simp [List.map_ofFn,List.sum_ofFn,Nat.mul_comm]

noncomputable def wickPairOperator (A:ι→WickOp d) (i:ι) (b:Bool) : WickOp d :=
  if b then A i else star (A i)

theorem wickPairTokenWord_product (A:ι→WickOp d) (f:Fin s→ι) :
    ((wickPairTokenWord s).map (wickTokenEval Empty.elim (wickPairOperator A) f)).prod=
      wickOrderedProduct (fun i=>star (A i)*A i) f := by
  unfold wickPairTokenWord wickOrderedProduct
  rw [List.map_flatten,List.prod_flatten,List.map_map,List.map_ofFn]
  congr 1

theorem wickPositiveFamily_power_expect (g:ι→ℝ) (A:ι→WickOp d) (ξ:Reused.Fk (Fin d)) (s:ℕ) :
    Inner.inner ℂ ξ (((wickPositiveFamily g A)^s) ξ)=
    wickIndependentExpect g (fun f:Fin s→ι=>
      Inner.inner ℂ ξ (((wickPairTokenWord s).map (wickTokenEval Empty.elim (wickPairOperator A) f)).prod ξ)) := by
  unfold wickPositiveFamily
  rw [wickOperatorPower_expand,LinearMap.sum_apply,inner_sum]
  unfold wickIndependentExpect
  apply Finset.sum_congr rfl
  intro f _
  rw [wickOrderedProduct_smul,LinearMap.smul_apply,inner_smul_right]
  simp only [wickPairTokenWord_product]
  unfold wickIndependentWeight
  rw [Complex.ofReal_prod]

end
end YangEvenCuts
