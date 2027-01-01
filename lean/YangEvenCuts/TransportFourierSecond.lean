import YangEvenCuts.TransportCharacterSecond
namespace YangEvenCuts
open scoped InnerProductSpace
open MeasureTheory
section
variable {n b c e r s t:ℕ}
attribute [local irreducible] transportRootSymbol transportPhase transportP transportShift twoFormLower pairCentralProj gradeProject gradeEmbed transportVolumeSymbol
set_option maxRecDepth 4096
set_option maxHeartbeats 300000 in
theorem transport_fourier_difference_second (w:Form (2*n) 2) (hw:IsUnit w)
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
    (f:ℝ × ℝ→ℂ) (μ:Measure (ℝ × ℝ)) (g:ℝ × ℝ→ℂ) (hg:Integrable g μ)
    (hf:∀ p, f (transportVolumeArg (twoFormLower w) (twoFormLower w) (twoFormLower w)
      (particleR n b) (particleR n c) (particleR n e) p)=
      ∫ u, g u*transportCharacter u (transportVolumeArg (twoFormLower w) (twoFormLower w) (twoFormLower w)
      (particleR n b) (particleR n c) (particleR n e) p) ∂μ):
    let R:=particleR n b
    let S:=particleR n c
    let T:=particleR n e
    let A:=twoFormLower w
    let V:=transportShift (transportP w R)
    let U:=transportShift (transportP w S)
    let Z:=transportShift (transportP w T)
    ‖transportVolumeSymbol A A A (V l) (U (j+1)) (Z h) x y z R S T (Real.sqrt (yang r (s+1) t)) f-
      transportVolumeSymbol A A A (V l) (U j) (Z (h+1)) x y z R S T (Real.sqrt (yang r s (t+1)))
        (fun p=>(Real.exp (-p.2):ℂ)*f p)‖≤
      ρ*(752*W₂*Real.sqrt eps/S+752*W₃*Real.sqrt eps/T)*(∫ u,‖g u‖ ∂μ):=by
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
  exact @transportVolumeSymbol_difference_fourier (2*n) A A A (V l) (U j) (Z (h+1)) (V l) (U (j+1)) (Z h)
    x y z R S T (Real.sqrt (yang r s (t+1))) (Real.sqrt (yang r (s+1) t))
    (fun p=>(Real.exp (-p.2):ℂ)) f μ g hg hf (ρ*(752*W₂*Real.sqrt eps/S+752*W₃*Real.sqrt eps/T))
    (by positivity) (fun u=>by
      obtain ⟨u,v⟩:=u
      exact transport_character_difference_second w hw hn hc hcn he hen l j h hl hj hh W₂ W₃ eps hwin₂ hwin₃ hjW hhW
        x y z hx hy hz hyC hzC hnx hny hnz ρ hρ hmax hmax' u v)
end
end YangEvenCuts
