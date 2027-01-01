import YangEvenCuts.WickExteriorWord
import YangEvenCuts.WickCostBounds

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickExteriorWord_append (L R:List (WickLabel d)) :
    wickExteriorWord (L++R)=wedgeFock (wickExteriorWord L) (wickExteriorWord R) := by
  induction L with
  | nil => simp [wickExteriorWord_nil,wedgeFock_vacuum_left]
  | cons a L ih =>
    rw [List.cons_append,wickExteriorWord_cons,ih,wickExteriorWord_cons,cre_eq_wedgeFock,cre_eq_wedgeFock,wedgeFock_assoc]

theorem wickFock_word_product (b:ℝ) (L R:List (WickLabel d)) :
    wickFock b (wickExteriorWord L)*wickFock b (wickExteriorWord R)=
      wickCrossScaled 1 b (fun X Y=>wickFock b (wedgeFock (wickExteriorWord X) (wickExteriorWord Y))) L R := by
  simp only [←wickExteriorWord_append,wickExteriorWord_map,wickCrossScaled_one]
  exact wickWord_cross_product b L R

theorem wickFock_word_inverse (b:ℝ) (L R:List (WickLabel d)) :
    wickFock b (wedgeFock (wickExteriorWord L) (wickExteriorWord R))=
      wickCrossScaled (-1) b (fun X Y=>wickFock b (wickExteriorWord X)*wickFock b (wickExteriorWord Y)) L R := by
  simp only [←wickExteriorWord_append,wickExteriorWord_map]
  exact wickWord_inverse_cross b L R

noncomputable def wickCoefficientCross (s:ℂ) (b:ℝ) (F:WickBifunction d) (v u:Reused.Fk (WickLabel d)) : WickOp d :=
  ∑ S:Finset (WickLabel d),∑ T:Finset (WickLabel d), (v S*u T) • wickCrossScaled s b F S.sort T.sort

theorem wickCoefficient_product (b:ℝ) (v u:Reused.Fk (WickLabel d)) :
    wickFock b v*wickFock b u=
      wickCoefficientCross 1 b (fun X Y=>wickFock b (wedgeFock (wickExteriorWord X) (wickExteriorWord Y))) v u := by
  rw [wickFock_apply,wickFock_apply,Finset.sum_mul,wickCoefficientCross]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  have hh:=wickFock_word_product b S.sort T.sort
  simp only [wickExteriorWord_map] at hh
  exact hh

set_option maxHeartbeats 1000000 in
theorem wickCoefficient_inverse (b:ℝ) (v u:Reused.Fk (WickLabel d)) :
    wickFock b (wedgeFock v u)=
      wickCoefficientCross (-1) b (fun X Y=>wickFock b (wickExteriorWord X)*wickFock b (wickExteriorWord Y)) v u := by
  conv_lhs => rw [←fockDelta_span v,←fockDelta_span u]
  simp only [wedgeFock_sum_left,wedgeFock_sum_right,wedgeFock_smul_left,wedgeFock_smul_right,map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm,wickCoefficientCross]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  rw [mul_comm (u T) (v S)]
  congr 1
  have hh:=wickFock_word_inverse b S.sort T.sort
  simp only [wickExteriorWord_sorted] at hh
  exact hh

end
end YangEvenCuts
