import YangEvenCuts.WickEulerEndpoint
import YangEvenCuts.WickEulerDouble

namespace YangEvenCuts
open scoped BigOperators
section
variable {d q k j:ℕ}
attribute [local irreducible] wickFock gradeEmbed

theorem wickEuler_endpoint_pairs (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B S₀:ℝ) (hB:(wickJ q:ℝ)≤B) (hBq:(q:ℝ)/4≤B)
    (hb:0≤b) (hb':b≤1) (hbd:b*(d:ℝ)=q) (hS:2*S₀=b*(1-b)*(d:ℝ)) (hSq:(q:ℝ)/2≤2*S₀)
    (ha:2+k≤2*wickJ q) (he:Even (2+k))
    (Tests:Set (WickOp d)) (ξ:Reused.Fk (Fin d)) (hξ:WickTestClass q (wickJ q) (wickM q) j Tests ξ)
    (v:Form (d+d) (2+k)) (hv:‖gradeEmbed v‖=1)
    (hprev:∀ a<2+k,∀ w:Form (d+d) a,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ q) a*‖gradeEmbed w‖)
    (hmax:∀ w:Form (d+d) (2+k),‖wickFock b (gradeEmbed w) ξ‖≤‖wickFock b (gradeEmbed v) ξ‖*‖gradeEmbed w‖)
    (hF:wickT B (wickJ q) (2+k)<‖wickFock b (gradeEmbed v) ξ‖) :
    (((2+k:ℕ):ℝ)/2)^2*‖wickFock b (gradeEmbed v) ξ‖^2*(1-(q:ℝ)^(-(2/5:ℝ)))^2≤
      2*S₀*(1+(q:ℝ)^(-(2/5:ℝ)))*
      ((∑ I:DetIndex (d+d) 2,‖wickFock b (gradeEmbed (partialContract v I)) ξ‖^2)+
       (q:ℝ)^(-(2/5:ℝ))*(wickT B (wickJ q) k)^2*(((2+k:ℕ):ℝ)/2)) := by
  have h:=wickEuler_endpoint_ordered hq hlarge b B S₀ hB hBq hb hb' hbd hS hSq ha (by omega) he Tests ξ hξ v hv hprev hmax hF
  rw [wickDoubleAnn_pair b ξ v,show 2+k-2=k by omega] at h
  nlinarith only [h]

end
end YangEvenCuts
