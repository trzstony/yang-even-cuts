import YangEvenCuts.TransportRoundedHeat
import YangEvenCuts.TransportPaperMatch
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def transportRawGrid (w:Form (2*n) 2) (x y z:PlaneFock n) (r s t:ℕ) (p:ℤ×ℤ):TransportSymbolFunctional:=
  let R:=particleR n r
  let S:=particleR n s
  let T:=particleR n t
  let A:=twoFormLower w
  let h:=transportCentersToNat r s t p
  transportVolumeLinear A A A (transportShift (transportP w R) p.1)
    (transportShift (transportP w S) p.2) (transportShift (transportP w T) (-p.1-p.2)) x y z R S T
    (Real.sqrt (yang h.1 h.2.1 h.2.2))

def transportAllowed (n r s t:ℕ) (K C:ℝ) (p:ℤ×ℤ):Prop:=
  |(p.1:ℝ)|≤C*K*Real.sqrt (particleR n r) ∧ |(p.2:ℝ)|≤C*K*Real.sqrt (particleR n s) ∧
    |(p.1:ℝ)+(p.2:ℝ)|≤C*K*Real.sqrt (particleR n t)

noncomputable def transportTruncatedGrid (w:Form (2*n) 2) (x y z:PlaneFock n) (r s t:ℕ)
    (K:ℝ) (f:TransportSymbol) (p:ℤ×ℤ):ℂ:=by
  classical
  exact if transportAllowed n r s t K 3 p then transportRawGrid w x y z r s t p f else 0

theorem transport_raw_grid_eq (w:Form (2*n) 2) (x y z:PlaneFock n) (r s t:ℕ) (m₁ m₂:ℤ)
    (p:ℤ×ℤ) (h₁: |(p.1:ℝ)|≤m₁) (h₂: |(p.2:ℝ)|≤m₂):
    transportRawGrid w x y z r s t p=transportGrid (b:=r) (c:=s) (e:=t) w x y z m₁ m₂ p.1 p.2:=by
  unfold transportRawGrid transportGrid
  dsimp only
  rw [transportIntClamp_eq m₁ p.1 (by exact_mod_cast (abs_le.mp h₁).1) (by exact_mod_cast (abs_le.mp h₁).2),
    transportIntClamp_eq m₂ p.2 (by exact_mod_cast (abs_le.mp h₂).1) (by exact_mod_cast (abs_le.mp h₂).2)]
  unfold transportCentersToNat
  dsimp only
  rw [show (t:ℤ)+(-p.1-p.2)=(t:ℤ)-p.1-p.2 by ring]

theorem transport_good_allowed (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t) (K:ℝ) (hK:0≤K)
    (p:ℤ×ℤ) (h₁: |(p.1:ℝ)|≤K*Real.sqrt (particleR (r+s+t) r))
    (h₂: |(p.2:ℝ)|≤K*Real.sqrt (particleR (r+s+t) s)):
    transportAllowed (r+s+t) r s t K 3 p:=by
  let n:=r+s+t
  have horder:=particleR_order hrs hst hr
  have hR:K*Real.sqrt (particleR n r)≤K*Real.sqrt (particleR n t):=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (horder.2.1.trans horder.2.2)) hK
  have hS:K*Real.sqrt (particleR n s)≤K*Real.sqrt (particleR n t):=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt horder.2.2) hK
  refine ⟨?_,?_,?_⟩
  · exact h₁.trans (by nlinarith only [show 0≤K*Real.sqrt (particleR n r) by positivity])
  · exact h₂.trans (by nlinarith only [show 0≤K*Real.sqrt (particleR n s) by positivity])
  · exact (abs_add_le _ _).trans (by nlinarith only [h₁,h₂,hR,hS,show 0≤K*Real.sqrt (particleR n t) by positivity])

theorem transport_truncated_grid_good (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (w:Form (2*(r+s+t)) 2) (x y z:PlaneFock (r+s+t)) (K:ℝ) (hK:0≤K)
    (m₁ m₂:ℤ) (hm₁:K*Real.sqrt (particleR (r+s+t) r)≤m₁) (hm₂:K*Real.sqrt (particleR (r+s+t) s)≤m₂)
    (f:TransportSymbol) (p:ℤ×ℤ)
    (h₁: |(p.1:ℝ)|≤K*Real.sqrt (particleR (r+s+t) r))
    (h₂: |(p.2:ℝ)|≤K*Real.sqrt (particleR (r+s+t) s)):
    transportTruncatedGrid w x y z r s t K f p=
      transportGrid (b:=r) (c:=s) (e:=t) w x y z m₁ m₂ p.1 p.2 f:=by
  unfold transportTruncatedGrid
  rw [if_pos (transport_good_allowed r s t hr hrs hst K hK p h₁ h₂),
    transport_raw_grid_eq w x y z r s t m₁ m₂ p (h₁.trans hm₁) (h₂.trans hm₂)]
end YangEvenCuts
