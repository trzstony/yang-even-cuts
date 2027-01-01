import YangEvenCuts.TransportCharacterBound
import YangEvenCuts.TransportVolumeFourier
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {n b c e r s t:ℕ}
attribute [local irreducible] twoFormLower transportPhase transportShift transportP gradeProject gradeEmbed
set_option maxRecDepth 4096
set_option maxHeartbeats 300000 in
theorem transport_physical_character_bound (w:Form (2*n) 2) (R S T D ρ:ℝ)
    (l₁ l₂ l₃:ℤ) (hl₁:(r:ℤ)=b+l₁) (hl₂:(s:ℤ)=c+l₂) (hl₃:(t:ℤ)=e+l₃)
    (hr:r≤n) (hs:s≤n) (ht:t≤n)
    (x y z:PlaneFock n) (hx:gradeProject (2*n) (2*b) x=x) (hy:gradeProject (2*n) (2*c) y=y)
    (hz:gradeProject (2*n) (2*e) z=z) (hnx:‖x‖≤1) (hny:‖y‖≤1) (hnz:‖z‖≤1)
    (hD:0<D) (hρ:0≤ρ) (hmax:maxVolume (2*n) (2*r) (2*s) (2*t)≤ρ*D) (u v:ℝ):
    ‖transportVolumeSymbol (twoFormLower w) (twoFormLower w) (twoFormLower w)
      (transportShift (transportP w R) l₁) (transportShift (transportP w S) l₂) (transportShift (transportP w T) l₃)
      x y z R S T D (transportCharacter (u,v))‖≤ρ:=by
  exact @transport_volume_character_bound (2*n) (2*r) (2*s) (2*t)
    (twoFormLower w) (twoFormLower w) (twoFormLower w)
    (transportShift (transportP w R) l₁) (transportShift (transportP w S) l₂) (transportShift (transportP w T) l₃)
    x y z R S T D ρ hD hρ (by omega) (by omega) (by omega) hmax hnx hny hnz
    (@transportShift_contract (PlaneFock n) _ _ _ (transportP w R) l₁)
    (@transportShift_contract (PlaneFock n) _ _ _ (transportP w S) l₂)
    (@transportShift_contract (PlaneFock n) _ _ _ (transportP w T) l₃)
    (fun a=>transport_phase_shift_grade w R a l₁ hl₁ x hx)
    (fun a=>transport_phase_shift_grade w S a l₂ hl₂ y hy)
    (fun a=>transport_phase_shift_grade w T a l₃ hl₃ z hz) u v
end
end YangEvenCuts
