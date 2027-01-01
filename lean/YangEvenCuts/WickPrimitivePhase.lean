import YangEvenCuts.WickNormalBlock
import YangEvenCuts.WickPrimitiveEmbedding

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def wickReversePhase : ℕ→ℂ
  | 0=>1
  | n+1=>(-1:ℂ)^n*wickReversePhase n

theorem wickReversePhase_norm (n:ℕ) : ‖wickReversePhase n‖=1:=by
  induction n with
  | zero=>simp [wickReversePhase]
  | succ n ih=>simp [wickReversePhase,norm_mul,norm_pow,ih]

theorem physicalAnn_move (a:Fin d) (L:List (Fin d)) :
    Reused.ann a*physicalOrderedAnn L=(-1:ℂ)^L.length • (physicalOrderedAnn L*Reused.ann a) := by
  induction L with
  | nil=>simp [physicalOrderedAnn]
  | cons c L ih =>
    rw [physicalOrderedAnn,←mul_assoc,ih,smul_mul_assoc,mul_assoc,physicalAnn_anti a c,mul_neg,smul_neg]
    rw [List.length_cons,pow_succ,mul_neg,mul_one,neg_smul,←mul_assoc]

theorem physicalOrderedAnn_reverse_phase (L:List (Fin d)) :
    physicalOrderedAnn L.reverse=wickReversePhase L.length • physicalOrderedAnn L:=by
  induction L with
  | nil=>simp [physicalOrderedAnn,wickReversePhase]
  | cons a L ih=>
    rw [List.reverse_cons,physicalOrderedAnn_append,physicalOrderedAnn,physicalOrderedAnn,one_mul,ih,mul_smul_comm,physicalAnn_move,smul_smul,List.length_cons,wickReversePhase,mul_comm]
    rfl

end
end YangEvenCuts
