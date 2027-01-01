import YangEvenCuts.SubsetCentralScale
namespace YangEvenCuts
open scoped BigOperators

theorem subset_alignment_numeric (A b N δ ε η:ℝ)
    (hA:0≤A) (hA1:A≤1) (hb:0≤b) (hb1:b≤1+δ)
    (hN:0≤N) (hδ:0≤δ) (hε:0≤ε) (hη:0≤η)
    (hbound:N≤A*b+ε) (hlower:1-η≤N^2):
    1-A≤η+δ+ε ∧ 1-A^2≤2*(η+δ+ε):=by
  have H:1-η≤N:=by
    by_cases h:N≤1
    · nlinarith [mul_le_of_le_one_right hN h]
    · linarith
  have Ha:A*b≤A+δ:=by
    have hh:=mul_le_mul_of_nonneg_left hb1 hA
    nlinarith only [hh,mul_le_of_le_one_right hδ hA1]
  have h:1-A≤η+δ+ε:=by linarith
  refine ⟨h,?_⟩
  have hh:=mul_le_mul_of_nonneg_left h (show 0≤2 by norm_num)
  nlinarith [sq_nonneg (1-A)]

end YangEvenCuts
