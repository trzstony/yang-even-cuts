import YangEvenCuts.FrameMaxPhase
import YangEvenCuts.FrameOneBodySquareNorm

namespace YangEvenCuts
attribute [local irreducible] frameExteriorMap frameExteriorForm wickHTest
open scoped BigOperators InnerProductSpace
section
variable {r s t:ℕ}
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)

theorem wickHTest_maximizer_bound
    (hr:0<r) (hs:0<s) (ht:0<t) (hrt:r≤t)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume d (2*r) (2*s) (2*t):ℂ))
    (H:Matrix (Fin d) (Fin d) ℂ) (hH:H.IsHermitian) (hHn:wickHSsq H=1) (α:ℝ) :
    let b:=slotFraction (r+s+t) s
    let γ:=oneBodyGamma (slotFraction (r+s+t) r) (slotFraction (r+s+t) t)
    ‖wickHTest H α (b*(Matrix.trace H).re) (gradeEmbed (WithLp.ofLp y))‖^2 ≤
      weightedEnvelope r s t/maximalVolumeSq d (2*r) (2*s) (2*t)*Real.exp (16/γ^2*α^2) := by
  dsimp only
  let b:=slotFraction (r+s+t) s
  let e:=hermitianFrame hH
  obtain ⟨u,v,w,hu,hv,hw,hey,he'⟩:= @frame_maximizer_preimage_middle r s t e x y z hx hy hz he
  have hvol:(volume3 (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)).re=maxVolume d (2*r) (2*s) (2*t):=by
    rw [he',Complex.ofReal_re]
  have hd:=oneBody_middle_diagonal hr hs ht hrt u v w hu hv hw hvol (fun i=>α*hH.eigenvalues i)
  dsimp only at hd
  have heig:∑ i:Fin d,(α*hH.eigenvalues i)^2=α^2:=by
    simp only [mul_pow,←Finset.mul_sum,←hermitian_HS_eigenvalues hH,hHn,mul_one]
  rw [heig] at hd
  have hyF:gradeEmbed (WithLp.ofLp y)=frameExteriorMap e (gradeEmbed (WithLp.ofLp v)):=by
    rw [←frameExteriorForm_embed,hey]
  rw [hyF]
  have hn := wickHTest_frame_normSq (n:=r+s+t) (k:=2*s) hH α b v
  exact hn.trans_le hd

end
end YangEvenCuts
