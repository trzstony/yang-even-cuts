import YangEvenCuts.TripleYangTheorem
import YangEvenCuts.PhysicalSpectrum
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000

def WedgeCommonFrame {r s t:ℕ} (x:Form (2*(r+s+t)) (2*r)) (y:Form (2*(r+s+t)) (2*s)):Prop:=
  ∃ e:Frame (2*(r+s+t)),∃ a b:ℂ,‖a‖=1∧‖b‖=1 ∧
    (∀ I,x I=a*Q (flatTwoForm e) r I) ∧ (∀ J,y J=b*Q (flatTwoForm e) s J)

theorem rigidityFlatUnit {n:ℕ} (e:Frame (2*n)) (j:ℕ) (hj:j≤n):
    IsUnit (Q (flatTwoForm e) j):=by
  have H:=subsetQ_norm_general (flatTwoForm e) j (rigidityFlatPower_pos e j hj)
  unfold IsUnit
  rw [←gradeEmbed_norm,H,one_pow]

theorem triple_to_wedge (r s t:ℕ)
    (H:∀ (x:Form (2*(r+s+t)) (2*r)) (y:Form (2*(r+s+t)) (2*s)) (z:Form (2*(r+s+t)) (2*t)),
      IsUnit x→IsUnit y→IsUnit z→‖volume3 x y z‖^2≤yang r s t ∧
        (‖volume3 x y z‖^2=yang r s t↔CommonFrame x y z)):
    ∀ (x:Form (2*(r+s+t)) (2*r)) (y:Form (2*(r+s+t)) (2*s)),IsUnit x→IsUnit y→
      normSq (wedge x y)≤yang r s t ∧ (normSq (wedge x y)=yang r s t↔WedgeCommonFrame (t:=t) x y):=by
  intro x y hx hy
  obtain ⟨hH,⟨z,hz,hzEq⟩⟩:=top_wedge_variational (by omega:2*r+2*s+2*t=2*(r+s+t)) (wedge x y)
  change ‖volume3 x y z‖^2=normSq (wedge x y) at hzEq
  have H0:=H x y z hx hy hz
  refine ⟨hzEq ▸ H0.1,?_⟩
  constructor
  · intro heq
    have H1:=H0.2.mp (hzEq.trans heq)
    obtain ⟨e,a,b,c,ha,hb,hc,_,_,_,hX,hY,hZ⟩:=H1
    exact ⟨e,a,b,ha,hb,hX,hY⟩
  · rintro ⟨e,a,b,ha,hb,hX,hY⟩
    let w:=Q (flatTwoForm e) t
    have hw:IsUnit w:=rigidityFlatUnit e t (by omega)
    have H1:CommonFrame x y w:=⟨e,a,b,1,ha,hb,by norm_num,
      rigidityFlatPower_pos e r (by omega),rigidityFlatPower_pos e s (by omega),rigidityFlatPower_pos e t (by omega),
      hX,hY,fun I=>by unfold w; simp⟩
    have Hw:‖volume3 x y w‖^2=yang r s t:=(H x y w hx hy hw).2.mpr H1
    have Hle:=hH w hw
    change ‖volume3 x y w‖^2≤normSq (wedge x y) at Hle
    exact le_antisymm (hzEq ▸ H0.1) (Hw ▸ Hle)

theorem sharp_yang_wedge_ordered (C:ℝ) (hC:0<C):
    ∃ N:ℕ,1≤N∧∀ r s t:ℕ,N ≤ r → r ≤ s → s ≤ t →(s:ℝ)≤ C*(r:ℝ)^2→
      (∀ (x:Form (2*(r+s+t)) (2*r)) (y:Form (2*(r+s+t)) (2*s)),IsUnit x→IsUnit y→
        normSq (wedge x y)≤yang r s t ∧ (normSq (wedge x y)=yang r s t↔WedgeCommonFrame (t:=t) x y)) ∧
      (∃ (x:Form (2*(r+s+t)) (2*r)) (y:Form (2*(r+s+t)) (2*s)),IsUnit x∧IsUnit y∧normSq (wedge x y)=yang r s t):=by
  obtain ⟨N,hN,H⟩:=sharp_yang_triple C hC
  refine ⟨N,hN,?_⟩
  intro r s t hr hrs hst hC
  have H':=triple_to_wedge r s t (H r s t hr hrs hst hC).1
  refine ⟨H',?_⟩
  let e:=standardFrame (2*(r+s+t))
  let x:=Q (flatTwoForm e) r
  let y:=Q (flatTwoForm e) s
  have hx:IsUnit x:=rigidityFlatUnit e r (by omega)
  have hy:IsUnit y:=rigidityFlatUnit e s (by omega)
  exact ⟨x,y,hx,hy,(H' x y hx hy).2.mpr ⟨e,1,1,by norm_num,by norm_num,fun I=>by simp [x],fun I=>by simp [y]⟩⟩

end YangEvenCuts
