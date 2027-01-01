import YangEvenCuts.TransportNeighbor
import YangEvenCuts.TransportPaperWeights
namespace YangEvenCuts
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem transport_neighbor_grid_data (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (K:ℝ) (hK:0≤K) (eps:ℝ) (m₁ m₂:ℤ)
    (hm₁:(m₁:ℝ)≤2*K*Real.sqrt (particleR (r+s+t) r))
    (hm₂:(m₂:ℝ)≤2*K*Real.sqrt (particleR (r+s+t) s))
    (H:TransportGridWindow (r+s+t) r s t m₁ m₂
      (12*K*Real.sqrt (particleR (r+s+t) r))
      (12*K*Real.sqrt (particleR (r+s+t) s))
      (12*K*Real.sqrt (particleR (r+s+t) t)) eps)
    (w:Form (2*(r+s+t)) 2) (x y z:PlaneFock (r+s+t)) (hw:IsUnit w)
    (hx:gradeProject (2*(r+s+t)) (2*r) x=x) (hy:gradeProject (2*(r+s+t)) (2*s) y=y)
    (hz:gradeProject (2*(r+s+t)) (2*t) z=z)
    (hxC:pairCentralProj (twoFormLower w) (particleR (r+s+t) r) eps x=x)
    (hyC:pairCentralProj (twoFormLower w) (particleR (r+s+t) s) eps y=y)
    (hzC:pairCentralProj (twoFormLower w) (particleR (r+s+t) t) eps z=z)
    (hnx:‖x‖≤1) (hny:‖y‖≤1) (hnz:‖z‖≤1):
    TransportGridData w x y z r s t m₁ m₂
      (12*K*Real.sqrt (particleR (r+s+t) r))
      (12*K*Real.sqrt (particleR (r+s+t) s))
      (12*K*Real.sqrt (particleR (r+s+t) t)) eps (transportRhoMax r s t K hK):=by
  refine ⟨H,hw,hx,hy,hz,hxC,hyC,hzC,hnx,hny,hnz,(by linarith [transportRhoMax_one_le r s t K hK]),?_⟩
  intro l j
  let n:=r+s+t
  let R:=particleR n r
  let S:=particleR n s
  let T:=particleR n t
  let p:ℤ×ℤ:=(transportIntClamp m₁ l,transportIntClamp m₂ j)
  have horder:=particleR_order hrs hst hr
  have hkR:0≤K*Real.sqrt R:=by positivity
  have hkS:0≤K*Real.sqrt S:=by positivity
  have hkT:0≤K*Real.sqrt T:=by positivity
  have hp₁:|(p.1:ℝ)|≤2*K*Real.sqrt R:=(transportIntClamp_abs m₁ H.hm₁ l).trans hm₁
  have hp₂:|(p.2:ℝ)|≤2*K*Real.sqrt S:=(transportIntClamp_abs m₂ H.hm₂ j).trans hm₂
  have hRT:K*Real.sqrt R≤K*Real.sqrt T:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (horder.2.1.trans horder.2.2)) hK
  have hST:K*Real.sqrt S≤K*Real.sqrt T:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt horder.2.2) hK
  have hp₃:|(p.1:ℝ)+(p.2:ℝ)|≤4*K*Real.sqrt T:=(abs_add_le _ _).trans (by linarith only [hp₁,hp₂,hRT,hST])
  have h₁:|(p.1:ℝ)|≤10*K*Real.sqrt R:=by linarith only [hp₁,hkR]
  have h₂:|(p.2:ℝ)|≤10*K*Real.sqrt S:=by linarith only [hp₂,hkS]
  have h₃:|(p.1:ℝ)+(p.2:ℝ)|≤10*K*Real.sqrt T:=by linarith only [hp₃,hkT]
  have hp:transportAllowed n r s t K 10 p:=⟨h₁,h₂,h₃⟩
  exact transport_neighborhood_volume_bound H K hK p hp (by linarith only [h₁,hkR])
    (by linarith only [h₂,hkS]) (by linarith only [h₃,hkT])

theorem transport_neighbor_allowed_bound (r s t:ℕ) (K:ℝ) (hK:0≤K) (eps:ℝ) (m₁ m₂:ℤ)
    (H:TransportGridWindow (r+s+t) r s t m₁ m₂
      (12*K*Real.sqrt (particleR (r+s+t) r))
      (12*K*Real.sqrt (particleR (r+s+t) s))
      (12*K*Real.sqrt (particleR (r+s+t) t)) eps)
    (p:ℤ×ℤ) (hp:transportAllowed (r+s+t) r s t K 3 p):
    let d:=transportCentersToNat r s t p
    maxVolume (2*(r+s+t)) (2*d.1) (2*d.2.1) (2*d.2.2)≤
      transportRhoMax r s t K hK*Real.sqrt (yang d.1 d.2.1 d.2.2):=by
  let n:=r+s+t
  have hR:0≤K*Real.sqrt (particleR n r):=by positivity
  have hS:0≤K*Real.sqrt (particleR n s):=by positivity
  have hT:0≤K*Real.sqrt (particleR n t):=by positivity
  have h₁:=hp.1
  have h₂:=hp.2.1
  have h₃:=hp.2.2
  exact transport_neighborhood_volume_bound H K hK p
    (by exact ⟨by linarith only [h₁,hR],by linarith only [h₂,hS],by linarith only [h₃,hT]⟩)
    (by linarith only [h₁,hR]) (by linarith only [h₂,hS]) (by linarith only [h₃,hT])
end YangEvenCuts
