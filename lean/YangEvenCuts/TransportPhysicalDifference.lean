import YangEvenCuts.TransportSlot
import YangEvenCuts.TransportVolumeExchange
namespace YangEvenCuts
open scoped InnerProductSpace

structure TransportWindowHyp (R W eps:ℝ):Prop where
  hW:1≤W
  hsmall:4*(W+1)≤R
  heps:0≤eps
  heps1:eps≤1/2
  hδ:2*(W+1)/R≤eps
  hbig:1≤W*Real.sqrt eps

section
variable {n b c e r s t:ℕ}
attribute [local irreducible] transportSlot transportRootSymbol transportPhase transportP transportShift twoFormLower pairCentralProj gradeProject gradeEmbed
set_option maxRecDepth 4096
set_option maxHeartbeats 400000 in
theorem transport_physical_difference (w:Form (2*n) 2) (hw:IsUnit w)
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
    (hmax':maxVolume (2*n) (2*(r+1)) (2*s) (2*t)≤ρ*Real.sqrt (yang (r+1) s t)):
    let R:=particleR n b
    let S:=particleR n c
    let T:=particleR n e
    ‖fullVolume (transportSlot w R (l+1) x) (transportSlot w S j y) (transportSlot w T h z)/
        (Real.sqrt (yang (r+1) s t):ℂ)-
      fullVolume (transportSlot w R l (transportRootSymbol (twoFormLower w) R (-1) x))
        (transportSlot w S j y)
        (transportSlot w T (h+1) (transportRootSymbol (twoFormLower w) T 1 z))/
        (Real.sqrt (yang r s (t+1)):ℂ)‖≤
        ρ*(752*W₁*Real.sqrt eps/R+752*W₃*Real.sqrt eps/T):=by
  dsimp only
  let R:=particleR n b
  let S:=particleR n c
  let T:=particleR n e
  let A:=twoFormLower w
  let xi:=transportRootSymbol A R (-1) x
  let zo:=transportRootSymbol A T 1 z
  let a:=transportSlot w R l xi
  let b':=transportSlot w R (l+1) x
  let y':=transportSlot w S j y
  let c':=transportSlot w T (h+1) zo
  let z':=transportSlot w T h z
  let α:=Real.sqrt R*transportLayerFactor n b l
  let β:=Real.sqrt T*transportLayerFactor n e h
  let E₁:=376*W₁*Real.sqrt eps/Real.sqrt R
  let E₃:=188*W₃*Real.sqrt eps/Real.sqrt T
  have hW₁:0≤W₁:=by linarith [hwin₁.hW]
  have hW₃:0≤W₃:=by linarith [hwin₃.hW]
  have heps:0≤eps:=hwin₁.heps
  have hR:0<R:=(transport_particleR_min hb hbn).1
  have hT:0<T:=(transport_particleR_min he hen).1
  have hc₁:1/2≤transportLayerFactor n b l:=(transport_layer_factor_sq hb hbn W₁ (by linarith [hwin₁.hW]) hwin₁.hsmall l hlW).2
  have hc₃:1/2≤transportLayerFactor n e h:=(transport_layer_factor_sq he hen W₃ (by linarith [hwin₃.hW]) hwin₃.hsmall h hhW).2
  have hα:0<α:=mul_pos (Real.sqrt_pos.2 hR) (by linarith)
  have hβ:0<β:=mul_pos (Real.sqrt_pos.2 hT) (by linarith)
  have hxiG:gradeProject (2*n) (2*b) xi=xi:=transport_slot_root_grade w R (-1) x hx
  have hxiC:pairCentralProj A R eps xi=xi:=@transportRootSymbol_central (PlaneFock n) _ _ _ A R eps (-1) x hxC
  have hzoG:gradeProject (2*n) (2*e) zo=zo:=transport_slot_root_grade w T 1 z hz
  have hxi:‖xi‖≤2:=(@transportRootSymbol_inv_bound (PlaneFock n) _ _ _ A R eps hwin₁.heps1 x hxC).trans (by linarith)
  have ha:gradeProject (2*n) (2*r) a=a:=transportSlot_grade w R l hl xi hxiG
  have hb':gradeProject (2*n) (2*(r+1)) b'=b':=transportSlot_grade w R (l+1) (by omega) x hx
  have hy':gradeProject (2*n) (2*s) y'=y':=transportSlot_grade w S j hj y hy
  have hc':gradeProject (2*n) (2*(t+1)) c'=c':=transportSlot_grade w T (h+1) (by omega) zo hzoG
  have hz':gradeProject (2*n) (2*t) z'=z':=transportSlot_grade w T h hh z hz
  have hna:‖a‖≤2:=(transportSlot_contract w R l xi).trans hxi
  have hny':‖y'‖≤1:=(transportSlot_contract w S j y).trans hny
  have hnz':‖z'‖≤1:=(transportSlot_contract w T h z).trans hnz
  have herr₁:=transport_slot_creation_step hb hbn w hw W₁ eps hwin₁.hW hwin₁.hsmall hwin₁.heps hwin₁.heps1 hwin₁.hδ hwin₁.hbig l hlW xi hxiC hxiG
  have hcancel:transportRootSymbol A R 1 xi=x:=by
    unfold xi
    rw [transportRootSymbol_comp,show (1:ℝ)+(-1)=0 by norm_num,transportRootSymbol_zero]
  dsimp only at herr₁
  rw [hcancel] at herr₁
  have hE₁:‖star A a-(α:ℂ) • b'‖≤E₁:=by
    apply herr₁.trans
    have hco:0≤188*W₁*Real.sqrt eps/Real.sqrt R:=by positivity
    change 188*W₁*Real.sqrt eps/Real.sqrt R*‖xi‖≤E₁
    calc
      _≤188*W₁*Real.sqrt eps/Real.sqrt R*2:=mul_le_mul_of_nonneg_left hxi hco
      _=E₁:=by unfold E₁; ring
  have herr₃:=transport_slot_creation_step he hen w hw W₃ eps hwin₃.hW hwin₃.hsmall hwin₃.heps hwin₃.heps1 hwin₃.hδ hwin₃.hbig h hhW z hzC hz
  have hE₃:‖star A z'-(β:ℂ) • c'‖≤E₃:=by
    apply herr₃.trans
    unfold E₃
    simpa using mul_le_mul_of_nonneg_left hnz (show 0≤188*W₃*Real.sqrt eps/Real.sqrt T by positivity)
  have hmatch:=transport_yang_scale_match hn hb hbn he hen l h hl hh
  have hex:=transport_volume_exchange_bound (k:=2*r) (k':=2*(r+1)) (l:=2*s) (m:=2*(t+1)) (m':=2*t)
    (by omega) (by omega) (by omega) (by omega) (by omega) a b' y' c' z' (star A a) (star A z')
    α β (Real.sqrt (yang r s (t+1))) (Real.sqrt (yang (r+1) s t)) ρ E₁ E₃
    hα hβ (Real.sqrt_pos.2 (yang_pos _ _ _)) (Real.sqrt_pos.2 (yang_pos _ _ _)) hρ
    (by unfold E₁; positivity) (by unfold E₃; positivity) hmatch hmax hmax'
    ha hb' hy' hc' hz' (transport_raise_grade_fixed w a ha) (transport_raise_grade_fixed w z' hz')
    hna hny' hnz' (transport_move_fock w a y' z' ha hy' hz') hE₁ hE₃
  apply hex.trans
  apply mul_le_mul_of_nonneg_left _ hρ
  apply add_le_add
  · rw [div_le_iff₀ hα]
    unfold E₁ α
    have hco:0≤752*W₁*Real.sqrt eps/Real.sqrt R:=by positivity
    have hcoeff:=mul_le_mul_of_nonneg_left hc₁ hco
    have heq:752*W₁*Real.sqrt eps/R*(Real.sqrt R*transportLayerFactor n b l)=
      (752*W₁*Real.sqrt eps/Real.sqrt R)*transportLayerFactor n b l:=by field_simp <;> rw [Real.sq_sqrt hR.le] <;> ring
    rw [heq]
    convert hcoeff using 1 <;> ring
  · rw [div_le_iff₀ hβ]
    unfold E₃ β
    have hco:0≤752*W₃*Real.sqrt eps/Real.sqrt T:=by positivity
    have hcoeff:=mul_le_mul_of_nonneg_left hc₃ hco
    have heq:752*W₃*Real.sqrt eps/T*(Real.sqrt T*transportLayerFactor n e h)=
      (752*W₃*Real.sqrt eps/Real.sqrt T)*transportLayerFactor n e h:=by field_simp <;> rw [Real.sq_sqrt hT.le] <;> ring
    rw [heq]
    convert hcoeff using 1 <;> ring
end
end YangEvenCuts
