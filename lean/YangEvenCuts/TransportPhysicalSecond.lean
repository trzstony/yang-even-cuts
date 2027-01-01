import YangEvenCuts.TransportPhysicalDifference
import YangEvenCuts.MaximumSymmetry
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {n b c e r s t:ℕ}
attribute [local irreducible] gradeProject gradeEmbed twoFormLower transportSlot transportRootSymbol fullVolume
theorem transport_volume_swap_slots {d k l m:ℕ} (a b c:Reused.Fk (Fin d))
    (ha:gradeProject d k a=a) (hb:gradeProject d l b=b) (hc:gradeProject d m c=c) (he:Even k):
    fullVolume a b c=fullVolume b a c:=by
  obtain ⟨x,hx⟩:=transport_grade_fixed_exists a ha
  obtain ⟨y,hy⟩:=transport_grade_fixed_exists b hb
  obtain ⟨z,hz⟩:=transport_grade_fixed_exists c hc
  rw [←hx,←hy,←hz]
  exact fullVolume_swap12 x y z he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem transport_physical_difference_second (w:Form (2*n) 2) (hw:IsUnit w)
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
    (hmax':maxVolume (2*n) (2*r) (2*(s+1)) (2*t)≤ρ*Real.sqrt (yang r (s+1) t)):
    let R:=particleR n b
    let S:=particleR n c
    let T:=particleR n e
    ‖fullVolume (transportSlot w R l x) (transportSlot w S (j+1) y) (transportSlot w T h z)/
        (Real.sqrt (yang r (s+1) t):ℂ)-
      fullVolume (transportSlot w R l x) (transportSlot w S j (transportRootSymbol (twoFormLower w) S (-1) y))
        (transportSlot w T (h+1) (transportRootSymbol (twoFormLower w) T 1 z))/
        (Real.sqrt (yang r s (t+1)):ℂ)‖≤
        ρ*(752*W₂*Real.sqrt eps/S+752*W₃*Real.sqrt eps/T):=by
  dsimp only
  let R:=particleR n b
  let S:=particleR n c
  let T:=particleR n e
  have hmax₁:maxVolume (2*n) (2*s) (2*r) (2*(t+1))≤ρ*Real.sqrt (yang s r (t+1)):=by
    rw [maxVolume_swap12 (by omega) (by omega) (by omega) (even_two_mul s) (even_two_mul r),yang_swap₁₂]
    exact hmax
  have hmax₂:maxVolume (2*n) (2*(s+1)) (2*r) (2*t)≤ρ*Real.sqrt (yang (s+1) r t):=by
    rw [maxVolume_swap12 (by omega) (by omega) (by omega) (even_two_mul (s+1)) (even_two_mul r),yang_swap₁₂]
    exact hmax'
  have hd:=transport_physical_difference w hw (by omega:n=s+r+t+1) hc hcn he hen j l h hj hl hh W₂ W₃ eps
    hwin₂ hwin₃ hjW hhW y x z hy hx hz hyC hzC hny hnx hnz ρ hρ hmax₁ hmax₂
  dsimp only at hd
  have hx':gradeProject (2*n) (2*r) (transportSlot w R l x)=transportSlot w R l x:=transportSlot_grade w R l hl x hx
  have hy':gradeProject (2*n) (2*(s+1)) (transportSlot w S (j+1) y)=transportSlot w S (j+1) y:=
    transportSlot_grade w S (j+1) (by omega) y hy
  have hz':gradeProject (2*n) (2*t) (transportSlot w T h z)=transportSlot w T h z:=transportSlot_grade w T h hh z hz
  have hy₀:=transport_slot_root_grade w S (-1) y hy
  have hz₀:=transport_slot_root_grade w T 1 z hz
  have hy'':gradeProject (2*n) (2*s) (transportSlot w S j (transportRootSymbol (twoFormLower w) S (-1) y))=
    transportSlot w S j (transportRootSymbol (twoFormLower w) S (-1) y):=transportSlot_grade w S j hj _ hy₀
  have hz'':gradeProject (2*n) (2*(t+1)) (transportSlot w T (h+1) (transportRootSymbol (twoFormLower w) T 1 z))=
    transportSlot w T (h+1) (transportRootSymbol (twoFormLower w) T 1 z):=transportSlot_grade w T (h+1) (by omega) _ hz₀
  rw [transport_volume_swap_slots _ _ _ hx' hy' hz' (even_two_mul r),
      transport_volume_swap_slots _ _ _ hx' hy'' hz'' (even_two_mul r)]
  rw [yang_swap₁₂ (s+1) r t,yang_swap₁₂ s r (t+1)] at hd
  exact hd
end
end YangEvenCuts
