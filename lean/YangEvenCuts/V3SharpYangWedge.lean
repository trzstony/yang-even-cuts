import YangEvenCuts.V3TripleYangTheorem
import YangEvenCuts.SharpYangWedge
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace ComplexOrder Matrix
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
theorem sharp_yang_v3_wedge_ordered:
    ∃ N:ℕ,1≤N∧∀ r s t:ℕ,N ≤ r → r ≤ s → s ≤ t →
      (∀ (x:Form (2*(r+s+t)) (2*r)) (y:Form (2*(r+s+t)) (2*s)),IsUnit x→IsUnit y→
        normSq (wedge x y)≤yang r s t ∧ (normSq (wedge x y)=yang r s t↔WedgeCommonFrame (t:=t) x y)) ∧
      (∃ (x:Form (2*(r+s+t)) (2*r)) (y:Form (2*(r+s+t)) (2*s)),IsUnit x∧IsUnit y∧normSq (wedge x y)=yang r s t):=by
  obtain ⟨N,hN,H⟩:=v3Sharp_yang_triple
  refine ⟨N,hN,?_⟩
  intro r s t hr hrs hst
  have H':=triple_to_wedge r s t (H r s t hr hrs hst).1
  refine ⟨H',?_⟩
  let e:=standardFrame (2*(r+s+t))
  let x:=Q (flatTwoForm e) r
  let y:=Q (flatTwoForm e) s
  have hx:IsUnit x:=rigidityFlatUnit e r (by omega)
  have hy:IsUnit y:=rigidityFlatUnit e s (by omega)
  exact ⟨x,y,hx,hy,(H' x y hx hy).2.mpr ⟨e,1,1,by norm_num,by norm_num,fun I=>by simp [x],fun I=>by simp [y]⟩⟩

end YangEvenCuts
