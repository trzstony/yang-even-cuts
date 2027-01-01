import YangEvenCuts.FrameOneBodyNorm

namespace YangEvenCuts
open scoped BigOperators
section
variable {n k:ℕ}
attribute [local irreducible] frameExteriorMap wickHTest frameDiagTest

theorem wickHTest_frame_normSq {H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ}
    (hH:H.IsHermitian) (α b:ℝ) (v:HilbertForm (2*n) k) :
    ‖wickHTest H α (b*(Matrix.trace H).re)
      (frameExteriorMap (hermitianFrame hH) (gradeEmbed (WithLp.ofLp v)))‖^2=
      centeredOneBodyNormSq b (fun i=>α*hH.eigenvalues i) v := by
  rw [hermitian_trace_real hH,wickHTest_frameExteriorMap,frameExteriorMap_norm,frameDiagTest_norm_grade]

end
end YangEvenCuts
