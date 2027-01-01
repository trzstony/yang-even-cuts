import YangEvenCuts.SharpYangProportional
namespace YangEvenCuts
open scoped BigOperators ComplexOrder Matrix
/-- In the physical B26 statement the rescaled reduction has its entire
range inside the actual antisymmetric left-particle space. -/
theorem sharp_yang_physical_support (a b c:ℕ)
    (ρ:Matrix (DetIndex (2*(a+b+c)) (2*a+2*b)) (DetIndex (2*(a+b+c)) (2*a+2*b)) ℂ)
    (U:TensorIndex (2*(a+b+c)) (2*a)):
    ∃ ψ:Form (2*(a+b+c)) (2*a),antiEmbed ψ=fun T=>physicalCut ρ T U:=
  physicalCut_support ρ U

/-- Exact scalar specialization back to the original m,h,k notation. -/
theorem B26Value_literal (m h k:ℕ) (hk:k≤h) (hh:h≤m):
    B26Value k (h-k) (m-h)=(h.choose k:ℝ)*((m-h+k).choose k:ℝ)/(m.choose k:ℝ):=by
  unfold B26Value
  rw [show k+(h-k)=h by omega,show k+(m-h)=m-h+k by omega,show h+(m-h)=m by omega]

end YangEvenCuts
