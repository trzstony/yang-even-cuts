import YangEvenCuts.WickMarkedTarget
import YangEvenCuts.WickMarkedPower
import YangEvenCuts.WickMarkedSampleReindex
import YangEvenCuts.WickMarkedSorted

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {F κ ι:Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
variable {d:ℕ}
local notation "s" => Fintype.card κ

theorem wickList_star_reverse_prod (xs:List (WickOp d)) :
    (xs.reverse.map star).prod=star xs.prod := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    rw [List.reverse_cons,List.map_append,List.prod_append,ih,List.map_cons,List.prod_cons,List.prod_cons,star_mul]
    simp

theorem wickOrderedTokens_direct_eval (fixed:F→WickOp d) (A:ι→WickOp d)
    (f:κ→ι) (e:Equiv.Perm (Fin s)) :
    ((wickOrderedTokens true e).map (wickTokenEval fixed (wickPairOperator A) f)).prod=
      wickOrderedProduct A ((wickSampleReindex (Fintype.equivFin κ) f)∘e) := by
  unfold wickOrderedTokens wickOrderedProduct
  rw [List.map_ofFn]
  simp [Function.comp_def,wickTokenEval,wickPairOperator,wickSampleReindex]

theorem wickOrderedTokens_adjoint_eval (fixed:F→WickOp d) (A:ι→WickOp d)
    (f:κ→ι) (e:Equiv.Perm (Fin s)) :
    (((wickOrderedTokens false e).reverse).map (wickTokenEval fixed (wickPairOperator A) f)).prod=
      star (wickOrderedProduct A ((wickSampleReindex (Fintype.equivFin κ) f)∘e)) := by
  have he:(wickOrderedTokens false e).map (wickTokenEval fixed (wickPairOperator A) f)=
    ((wickOrderedTokens true e).map (wickTokenEval fixed (wickPairOperator A) f)).map star:=by
    unfold wickOrderedTokens
    simp [List.map_ofFn,Function.comp_def,wickTokenEval,wickPairOperator]
  rw [List.map_reverse,he,←List.map_reverse,wickList_star_reverse_prod,wickOrderedTokens_direct_eval]

noncomputable def wickFixedSubword (fixed:F→WickOp d) (W:List (WickMarkedToken F κ)) : WickOp d :=
  ((W.filterMap (fun x=>match x with | .inl i=>some (fixed i) | .inr _=>none))).prod

theorem wickFixedSubword_eval (fixed:F→WickOp d) (marked:ι→Bool→WickOp d) (f:κ→ι)
    (W:List (WickMarkedToken F κ)) :
    ((W.filter wickTokenFixed).map (wickTokenEval fixed marked f)).prod=wickFixedSubword fixed W := by
  induction W with
  | nil=>rfl
  | cons x W ih=>
    cases x <;> simp [wickTokenFixed,wickTokenEval,wickFixedSubword,List.filter_cons,ih]

theorem wickSortedTarget_inner (fixed:F→WickOp d) (A:ι→WickOp d)
    (ξ:Reused.Fk (Fin d)) (f:κ→ι) (W:List (WickMarkedToken F κ)) (e e':Equiv.Perm (Fin s)) :
    Inner.inner ℂ ξ (((wickSortedTarget W e e').map (wickTokenEval fixed (wickPairOperator A) f)).prod ξ)=
      Inner.inner ℂ (wickSampleWord A ξ ((wickSampleReindex (Fintype.equivFin κ) f)∘e))
       (wickFixedSubword fixed W (wickSampleWord A ξ ((wickSampleReindex (Fintype.equivFin κ) f)∘e'))) := by
  unfold wickSortedTarget
  rw [List.map_append,List.map_append,List.prod_append,List.prod_append,wickOrderedTokens_adjoint_eval,
    wickOrderedTokens_direct_eval,wickFixedSubword_eval,mul_assoc,mul_apply_eq_comp,mul_apply_eq_comp,
    LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  rfl

end
end YangEvenCuts
