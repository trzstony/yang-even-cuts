import YangEvenCuts.TransportActualCostEdge
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n b c e r s t:ℕ}
attribute [local irreducible] transportRootSymbol transportPhase transportP transportShift twoFormLower pairCentralProj gradeProject gradeEmbed transportVolumeSymbol transportVolumeLinear
set_option maxRecDepth 4096
set_option maxHeartbeats 300000 in
theorem transport_actual_edge_second (w:Form (2*n) 2) (hw:IsUnit w)
    (hn:n=r+s+t+1) (hc:0<c) (hcn:c<n) (he:0<e) (hen:e<n)
    (l j h:ℤ) (hl:(r:ℤ)=b+l) (hj:(s:ℤ)=c+j) (hh:(t:ℤ)=e+h)
    (W₂ W₃ eps:ℝ) (hwin₂:TransportWindowHyp (particleR n c) W₂ eps)
    (hwin₃:TransportWindowHyp (particleR n e) W₃ eps) (hjW:|(j:ℝ)|≤W₂) (hhW:|(h:ℝ)|≤W₃)
    (x y z:PlaneFock n) (hx:gradeProject (2*n) (2*b) x=x) (hy:gradeProject (2*n) (2*c) y=y)
    (hz:gradeProject (2*n) (2*e) z=z)
    (hxC:pairCentralProj (twoFormLower w) (particleR n b) eps x=x)
    (hyC:pairCentralProj (twoFormLower w) (particleR n c) eps y=y)
    (hzC:pairCentralProj (twoFormLower w) (particleR n e) eps z=z)
    (hnx:‖x‖≤1) (hny:‖y‖≤1) (hnz:‖z‖≤1) (ρ:ℝ) (hρ:0≤ρ)
    (hmax:maxVolume (2*n) (2*r) (2*s) (2*(t+1))≤ρ*Real.sqrt (yang r s (t+1)))
    (hmax':maxVolume (2*n) (2*r) (2*(s+1)) (2*t)≤ρ*Real.sqrt (yang r (s+1) t)):
    let R:=particleR n b
    let S:=particleR n c
    let T:=particleR n e
    let A:=twoFormLower w
    let V:=transportShift (transportP w R)
    let U:=transportShift (transportP w S)
    let Z:=transportShift (transportP w T)
    TransportEdgeHyp (transportBox eps) (fun p=>(p.2:ℂ))
      (transportVolumeLinear A A A (V l) (U j) (Z (h+1)) x y z R S T (Real.sqrt (yang r s (t+1))))
      (transportVolumeLinear A A A (V l) (U (j+1)) (Z h) x y z R S T (Real.sqrt (yang r (s+1) t)))
      ρ (ρ*(752*W₂*Real.sqrt eps/S+752*W₃*Real.sqrt eps/T)):=by
  dsimp only
  let R:=particleR n b
  let S:=particleR n c
  let T:=particleR n e
  let A:=twoFormLower w
  let V:=transportShift (transportP w R)
  let U:=transportShift (transportP w S)
  let Z:=transportShift (transportP w T)
  have hS:0<S:=(transport_particleR_min hc hcn).1
  have hT:0<T:=(transport_particleR_min he hen).1
  have hW₂:0≤W₂:=by linarith [hwin₂.hW]
  have hW₃:0≤W₃:=by linarith [hwin₃.hW]
  have heps:0≤eps:=hwin₂.heps
  refine ⟨hρ,by positivity,?_,?_,?_⟩
  · intro f M hf
    rw [transportVolumeLinear_apply]
    refine @transportVolumeSymbol_cost_bound (2*n) A A A (V l) (U j) (Z (h+1)) x y z R S T _ eps heps hwin₂.heps1 hxC hyC hzC f M hf ρ hρ ?_
    intro u
    obtain ⟨u,v⟩:=u
    exact transport_physical_character_bound w R S T _ ρ l j (h+1) hl hj (by omega)
      (by omega) (by omega) (by omega) x y z hx hy hz hnx hny hnz (Real.sqrt_pos.2 (yang_pos _ _ _)) hρ hmax u v
  · intro f M hf
    rw [transportVolumeLinear_apply]
    refine @transportVolumeSymbol_cost_bound (2*n) A A A (V l) (U (j+1)) (Z h) x y z R S T _ eps heps hwin₂.heps1 hxC hyC hzC f M hf ρ hρ ?_
    intro u
    obtain ⟨u,v⟩:=u
    exact transport_physical_character_bound w R S T _ ρ l (j+1) h hl (by omega) hh
      (by omega) (by omega) (by omega) x y z hx hy hz hnx hny hnz (Real.sqrt_pos.2 (yang_pos _ _ _)) hρ hmax' u v
  · intro f M hf
    rw [transportVolumeLinear_apply,transportVolumeLinear_apply]
    have hExp (p:ℝ × ℝ):Complex.exp (-(p.2:ℂ))=(Real.exp (-p.2):ℂ):=by rw [Complex.ofReal_exp,Complex.ofReal_neg]
    simp_rw [hExp]
    refine @transportVolumeSymbol_cost_difference (2*n) A A A (V l) (U j) (Z (h+1)) (V l) (U (j+1)) (Z h)
      x y z R S T _ _ eps heps hwin₂.heps1 hxC hyC hzC _ f M hf _ (by positivity) ?_
    intro u
    obtain ⟨u,v⟩:=u
    exact transport_character_difference_second w hw hn hc hcn he hen l j h hl hj hh W₂ W₃ eps hwin₂ hwin₃ hjW hhW
      x y z hx hy hz hyC hzC hnx hny hnz ρ hρ hmax hmax' u v
end
end YangEvenCuts
