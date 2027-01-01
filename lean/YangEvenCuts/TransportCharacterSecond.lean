import YangEvenCuts.TransportPhysicalSecond
import YangEvenCuts.TransportVolumeFourier
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {n b c e r s t:ℕ}
attribute [local irreducible] transportRootSymbol transportPhase transportP transportShift twoFormLower pairCentralProj gradeProject gradeEmbed transportVolumeSymbol transportSymbol spectralDiag fullVolume
set_option maxRecDepth 4096
set_option maxHeartbeats 400000 in
theorem transport_character_difference_second (w:Form (2*n) 2) (hw:IsUnit w)
    (hn:n=r+s+t+1) (hc:0<c) (hcn:c<n) (he:0<e) (hen:e<n)
    (l j h:ℤ) (hl:(r:ℤ)=b+l) (hj:(s:ℤ)=c+j) (hh:(t:ℤ)=e+h)
    (W₂ W₃ eps:ℝ) (hwin₂:TransportWindowHyp (particleR n c) W₂ eps)
    (hwin₃:TransportWindowHyp (particleR n e) W₃ eps) (hjW:|(j:ℝ)|≤W₂) (hhW:|(h:ℝ)|≤W₃)
    (x y z:PlaneFock n) (hx:gradeProject (2*n) (2*b) x=x) (hy:gradeProject (2*n) (2*c) y=y)
    (hz:gradeProject (2*n) (2*e) z=z)
    (hyC:pairCentralProj (twoFormLower w) (particleR n c) eps y=y)
    (hzC:pairCentralProj (twoFormLower w) (particleR n e) eps z=z)
    (hnx:‖x‖≤1) (hny:‖y‖≤1) (hnz:‖z‖≤1) (ρ:ℝ) (hρ:0≤ρ)
    (hmax:maxVolume (2*n) (2*r) (2*s) (2*(t+1))≤ρ*Real.sqrt (yang r s (t+1)))
    (hmax':maxVolume (2*n) (2*r) (2*(s+1)) (2*t)≤ρ*Real.sqrt (yang r (s+1) t))
    (u v:ℝ):
    let R:=particleR n b
    let S:=particleR n c
    let T:=particleR n e
    let A:=twoFormLower w
    let V:=transportShift (transportP w R)
    let U:=transportShift (transportP w S)
    let Z:=transportShift (transportP w T)
    ‖transportVolumeSymbol A A A (V l) (U (j+1)) (Z h) x y z R S T (Real.sqrt (yang r (s+1) t)) (transportCharacter (u,v))-
      transportVolumeSymbol A A A (V l) (U j) (Z (h+1)) x y z R S T (Real.sqrt (yang r s (t+1)))
        (fun p=>(Real.exp (-p.2):ℂ)*transportCharacter (u,v) p)‖≤
      ρ*(752*W₂*Real.sqrt eps/S+752*W₃*Real.sqrt eps/T):=by
  dsimp only
  let R:=particleR n b
  let S:=particleR n c
  let T:=particleR n e
  let A:=twoFormLower w
  let X:=transportPhase A R u x
  let Y:=transportPhase A S v y
  let Z:=transportPhase A T (-u-v) z
  have hXG:=transport_slot_phase_grade w R u x hx
  have hYG:=transport_slot_phase_grade w S v y hy
  have hZG:=transport_slot_phase_grade w T (-u-v) z hz
  have hYC:=@transportPhase_central (PlaneFock n) _ _ _ A S eps v y hyC
  have hZC:=@transportPhase_central (PlaneFock n) _ _ _ A T eps (-u-v) z hzC
  have hnX:‖X‖≤1:=(@transportPhase_norm (PlaneFock n) _ _ _ A R u x).le.trans hnx
  have hnY:‖Y‖≤1:=(@transportPhase_norm (PlaneFock n) _ _ _ A S v y).le.trans hny
  have hnZ:‖Z‖≤1:=(@transportPhase_norm (PlaneFock n) _ _ _ A T (-u-v) z).le.trans hnz
  have hD:=transport_physical_difference_second w hw hn hc hcn he hen l j h hl hj hh W₂ W₃ eps hwin₂ hwin₃ hjW hhW
    X Y Z hXG hYG hZG hYC hZC hnX hnY hnZ ρ hρ hmax hmax'
  have hf:(fun p:ℝ × ℝ=>(Real.exp (-p.2):ℂ)*transportCharacter (u,v) p)=
      (fun p:ℝ × ℝ=>(Real.exp ((0:ℝ)*p.1+(-1)*p.2):ℂ)*transportCharacter (u,v) p):=by
    funext p; simp
  rw [transport_volume_expansion (d:=2*n),hf,transport_volume_tilt_expansion (d:=2*n)]
  simp only [transportRootSymbol_zero,show -(0:ℝ)-(-1)=1 by norm_num]
  dsimp only at hD
  unfold X Y Z transportSlot at hD
  unfold transportPhase at hD ⊢
  exact hD
end
end YangEvenCuts
