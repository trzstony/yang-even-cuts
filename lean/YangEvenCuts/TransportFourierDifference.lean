import YangEvenCuts.TransportCharacterDifference
namespace YangEvenCuts
open scoped InnerProductSpace
open MeasureTheory
section
variable {n b c e r s t:ℕ}
attribute [local irreducible] transportRootSymbol transportPhase transportP transportShift twoFormLower pairCentralProj gradeProject gradeEmbed transportVolumeSymbol
set_option maxRecDepth 4096
set_option maxHeartbeats 300000 in
theorem transport_fourier_difference_first (w:Form (2*n) 2) (hw:IsUnit w)
    (hn:n=r+s+t+1) (hb:0<b) (hbn:b<n) (he:0<e) (hen:e<n)
    (l j h:ℤ) (hl:(r:ℤ)=b+l) (hj:(s:ℤ)=c+j) (hh:(t:ℤ)=e+h)
    (W₁ W₃ eps:ℝ) (hwin₁:TransportWindowHyp (particleR n b) W₁ eps)
    (hwin₃:TransportWindowHyp (particleR n e) W₃ eps) (hlW:|(l:ℝ)|≤W₁) (hhW:|(h:ℝ)|≤W₃)
    (x y z:PlaneFock n) (hx:gradeProject (2*n) (2*b) x=x) (hy:gradeProject (2*n) (2*c) y=y)
    (hz:gradeProject (2*n) (2*e) z=z)
    (hxC:pairCentralProj (twoFormLower w) (particleR n b) eps x=x)
    (hzC:pairCentralProj (twoFormLower w) (particleR n e) eps z=z)
    (hnx:‖x‖≤1) (hny:‖y‖≤1) (hnz:‖z‖≤1) (ρ:ℝ) (hρ:0≤ρ)
    (hmax:maxVolume (2*n) (2*r) (2*s) (2*(t+1))≤ρ*Real.sqrt (yang r s (t+1)))
    (hmax':maxVolume (2*n) (2*(r+1)) (2*s) (2*t)≤ρ*Real.sqrt (yang (r+1) s t))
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
    ‖transportVolumeSymbol A A A (V (l+1)) (U j) (Z h) x y z R S T (Real.sqrt (yang (r+1) s t)) f-
      transportVolumeSymbol A A A (V l) (U j) (Z (h+1)) x y z R S T (Real.sqrt (yang r s (t+1)))
        (fun p=>(Real.exp (-p.1):ℂ)*f p)‖≤
      ρ*(752*W₁*Real.sqrt eps/R+752*W₃*Real.sqrt eps/T)*(∫ u,‖g u‖ ∂μ):=by
  dsimp only
  let R:=particleR n b
  let S:=particleR n c
  let T:=particleR n e
  let A:=twoFormLower w
  let V:=transportShift (transportP w R)
  let U:=transportShift (transportP w S)
  let Z:=transportShift (transportP w T)
  have hR:0<R:=(transport_particleR_min hb hbn).1
  have hT:0<T:=(transport_particleR_min he hen).1
  have hW₁:0≤W₁:=by linarith [hwin₁.hW]
  have hW₃:0≤W₃:=by linarith [hwin₃.hW]
  have heps:0≤eps:=hwin₁.heps
  exact @transportVolumeSymbol_difference_fourier (2*n) A A A (V l) (U j) (Z (h+1)) (V (l+1)) (U j) (Z h)
    x y z R S T (Real.sqrt (yang r s (t+1))) (Real.sqrt (yang (r+1) s t))
    (fun p=>(Real.exp (-p.1):ℂ)) f μ g hg hf (ρ*(752*W₁*Real.sqrt eps/R+752*W₃*Real.sqrt eps/T))
    (by positivity) (fun u=>by
      obtain ⟨u,v⟩:=u
      exact transport_character_difference_first w hw hn hb hbn he hen l j h hl hj hh W₁ W₃ eps hwin₁ hwin₃ hlW hhW
        x y z hx hy hz hxC hzC hnx hny hnz ρ hρ hmax hmax' u v)
end
end YangEvenCuts
