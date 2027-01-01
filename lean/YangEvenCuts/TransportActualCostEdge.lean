import YangEvenCuts.TransportCostSupport
import YangEvenCuts.TransportCharacterDifference
import YangEvenCuts.TransportCharacterSecond
import YangEvenCuts.TransportPhysicalCharacter
import YangEvenCuts.TransportEdgeError
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}
local notation "H" => Reused.Fk (Fin d)

noncomputable def transportVolumeLinear (A B C V U Z:EndOp H) (x y z:H) (R S T D:ℝ):TransportSymbolFunctional where
  toFun:=transportVolumeSymbol A B C V U Z x y z R S T D
  map_add' f g:=by
    exact transportVolumeSymbol_add A B C V U Z x y z R S T D f g
  map_smul' a f:=by
    change transportVolumeSymbol A B C V U Z x y z R S T D (fun p=>a*f p)=a*transportVolumeSymbol A B C V U Z x y z R S T D f
    simp only [transportVolumeSymbol_asFunctional,transportFunctional_mul_const]

theorem transportVolumeLinear_apply (A B C V U Z:EndOp H) (x y z:H) (R S T D:ℝ) (f:TransportSymbol):
    transportVolumeLinear A B C V U Z x y z R S T D f=
    transportVolumeSymbol A B C V U Z x y z R S T D f:=rfl
end

section
variable {n b c e r s t:ℕ}
attribute [local irreducible] transportRootSymbol transportPhase transportP transportShift twoFormLower pairCentralProj gradeProject gradeEmbed transportVolumeSymbol transportVolumeLinear
set_option maxRecDepth 4096
set_option maxHeartbeats 300000 in
theorem transport_actual_edge_first (w:Form (2*n) 2) (hw:IsUnit w)
    (hn:n=r+s+t+1) (hb:0<b) (hbn:b<n) (he:0<e) (hen:e<n)
    (l j h:ℤ) (hl:(r:ℤ)=b+l) (hj:(s:ℤ)=c+j) (hh:(t:ℤ)=e+h)
    (W₁ W₃ eps:ℝ) (hwin₁:TransportWindowHyp (particleR n b) W₁ eps)
    (hwin₃:TransportWindowHyp (particleR n e) W₃ eps) (hlW:|(l:ℝ)|≤W₁) (hhW:|(h:ℝ)|≤W₃)
    (x y z:PlaneFock n) (hx:gradeProject (2*n) (2*b) x=x) (hy:gradeProject (2*n) (2*c) y=y)
    (hz:gradeProject (2*n) (2*e) z=z)
    (hxC:pairCentralProj (twoFormLower w) (particleR n b) eps x=x)
    (hyC:pairCentralProj (twoFormLower w) (particleR n c) eps y=y)
    (hzC:pairCentralProj (twoFormLower w) (particleR n e) eps z=z)
    (hnx:‖x‖≤1) (hny:‖y‖≤1) (hnz:‖z‖≤1) (ρ:ℝ) (hρ:0≤ρ)
    (hmax:maxVolume (2*n) (2*r) (2*s) (2*(t+1))≤ρ*Real.sqrt (yang r s (t+1)))
    (hmax':maxVolume (2*n) (2*(r+1)) (2*s) (2*t)≤ρ*Real.sqrt (yang (r+1) s t)):
    let R:=particleR n b
    let S:=particleR n c
    let T:=particleR n e
    let A:=twoFormLower w
    let V:=transportShift (transportP w R)
    let U:=transportShift (transportP w S)
    let Z:=transportShift (transportP w T)
    TransportEdgeHyp (transportBox eps) (fun p=>(p.1:ℂ))
      (transportVolumeLinear A A A (V l) (U j) (Z (h+1)) x y z R S T (Real.sqrt (yang r s (t+1))))
      (transportVolumeLinear A A A (V (l+1)) (U j) (Z h) x y z R S T (Real.sqrt (yang (r+1) s t)))
      ρ (ρ*(752*W₁*Real.sqrt eps/R+752*W₃*Real.sqrt eps/T)):=by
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
  refine ⟨hρ,by positivity,?_,?_,?_⟩
  · intro f M hf
    rw [transportVolumeLinear_apply]
    refine @transportVolumeSymbol_cost_bound (2*n) A A A (V l) (U j) (Z (h+1)) x y z R S T _ eps heps hwin₁.heps1 hxC hyC hzC f M hf ρ hρ ?_
    intro u
    obtain ⟨u,v⟩:=u
    exact transport_physical_character_bound w R S T _ ρ l j (h+1) hl hj (by omega)
      (by omega) (by omega) (by omega) x y z hx hy hz hnx hny hnz (Real.sqrt_pos.2 (yang_pos _ _ _)) hρ hmax u v
  · intro f M hf
    rw [transportVolumeLinear_apply]
    refine @transportVolumeSymbol_cost_bound (2*n) A A A (V (l+1)) (U j) (Z h) x y z R S T _ eps heps hwin₁.heps1 hxC hyC hzC f M hf ρ hρ ?_
    intro u
    obtain ⟨u,v⟩:=u
    exact transport_physical_character_bound w R S T _ ρ (l+1) j h (by omega) hj hh
      (by omega) (by omega) (by omega) x y z hx hy hz hnx hny hnz (Real.sqrt_pos.2 (yang_pos _ _ _)) hρ hmax' u v
  · intro f M hf
    rw [transportVolumeLinear_apply,transportVolumeLinear_apply]
    have hExp (p:ℝ × ℝ):Complex.exp (-(p.1:ℂ))=(Real.exp (-p.1):ℂ):=by rw [Complex.ofReal_exp,Complex.ofReal_neg]
    simp_rw [hExp]
    refine @transportVolumeSymbol_cost_difference (2*n) A A A (V l) (U j) (Z (h+1)) (V (l+1)) (U j) (Z h)
      x y z R S T _ _ eps heps hwin₁.heps1 hxC hyC hzC _ f M hf _ (by positivity) ?_
    intro u
    obtain ⟨u,v⟩:=u
    exact transport_character_difference_first w hw hn hb hbn he hen l j h hl hj hh W₁ W₃ eps hwin₁ hwin₃ hlW hhW
      x y z hx hy hz hxC hzC hnx hny hnz ρ hρ hmax hmax' u v
end
end YangEvenCuts
