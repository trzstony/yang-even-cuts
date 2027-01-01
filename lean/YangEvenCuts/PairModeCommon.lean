import YangEvenCuts.PairModeRecovery
import YangEvenCuts.ConcentrationLemma42

namespace YangEvenCuts
section
variable {r s t:ℕ}
local notation "n" => r+s+t
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)
local notation "R₁" => particleR n r
local notation "R₂" => particleR n s
local notation "R₃" => particleR n t
local notation "K" => transferConstant d (2*r) (2*s) (2*t) R₁ R₂ R₃
local notation "σ" => concentrationSigma r K

theorem pairMode_square_transfer (a b δ e:ℝ) (ha:0 ≤ a) (hb:0 ≤ b)
    (hδ:0 ≤ δ) (he:0 ≤ e) (h:1-e ≤ b^2) (hab:|a-b| ≤ δ) :
    1-2*(e+δ) ≤ a^2 := by
  have hb':1-e ≤ b:=by
    by_cases h':1 ≤ b
    · linarith
    · nlinarith [mul_nonneg hb (show 0 ≤ 1-b by linarith)]
  have ha':1-e-δ ≤ a:=by
    have hh: -δ ≤ a-b:=(abs_le.mp hab).1
    linarith
  nlinarith [sq_nonneg (a-1)]

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem pairMode_common_bound (hr:0 < r) (hrs:r ≤ s) (hst:s ≤ t)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t))
    (w:Form d 2) (hw:IsUnit w) (e:ℝ) (he0:0 ≤ e)
    (hmid:1-e ≤ ‖normalizedLower R₂ w (gradeEmbed (WithLp.ofLp y))‖^2) (j:Fin 3) :
    1-2*(e+32*concentrationConstant*σ) ≤ 
      ‖normalizedLower (physicalSlotR R₁ R₂ R₃ j) w (physicalSlot x y z j)‖^2 := by
  let a:=‖normalizedLower (physicalSlotR R₁ R₂ R₃ j) w (physicalSlot x y z j)‖
  let b:=‖normalizedLower R₂ w (gradeEmbed (WithLp.ofLp y))‖
  let m:=physicalCenter w R₁ R₂ R₃ x y z
  have ha := (maximizing_triple_concentration hr hrs hst x y z hx hy hz he w hw j).2.1
  have hb := (maximizing_triple_concentration hr hrs hst x y z hx hy hz he w hw (1:Fin 3)).2.1
  change |a-m| ≤ 16*concentrationConstant*σ at ha
  change |b-m| ≤ 16*concentrationConstant*σ at hb
  have hab:|a-b| ≤ 32*concentrationConstant*σ:=by
    rw [show a-b=(a-m)+(m-b) by ring]
    have h:=abs_add_le (a-m) (m-b)
    rw [abs_sub_comm m b] at h
    linarith
  have hδ:0 ≤ 32*concentrationConstant*σ:=(abs_nonneg _).trans hab
  exact pairMode_square_transfer a b _ e (norm_nonneg _) (norm_nonneg _) hδ he0 hmid hab

end
end YangEvenCuts
