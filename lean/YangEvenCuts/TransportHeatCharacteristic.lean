import YangEvenCuts.TransportRawGridBound
namespace YangEvenCuts
open MeasureTheory
set_option maxHeartbeats 300000

theorem transport_heat_one_characteristic (a b c:ℝ) (v:ℝ×ℝ):
    transportHeatSymbol (a^2) (b^2+c^2) (a*b) 1 v=
    ∫ u,transportCharacter u v ∂transportGaussianMeasure a b c:=by
  rw [transportGaussian_character]
  unfold transportHeatSymbol transportCovQuadratic
  congr 2
  ring

theorem transport_heat_one_cost (a b c:ℝ) (S:Set (ℝ×ℝ)):
    TransportFourierCost S (transportHeatSymbol (a^2) (b^2+c^2) (a*b) 1) 1:=by
  have H:=transportCost_param (transportGaussianMeasure a b c) (fun _=> (1:ℂ)) id measurable_id
    (integrable_const _) S (transportHeatSymbol (a^2) (b^2+c^2) (a*b) 1)
    (fun p _=>by simpa only [id_eq,one_mul] using transport_heat_one_characteristic a b c p)
  simpa [measureReal_def] using H
end YangEvenCuts
