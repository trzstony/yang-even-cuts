import YangEvenCuts.V3TripleYangTheorem
import YangEvenCuts.SharpYangPermutation
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace ComplexOrder Matrix
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
def SharpYangV3Range (N a b c:ℕ):Prop:=
   ∃ r s t:ℕ,N ≤ r∧r ≤ s∧s ≤ t∧
     ((a=r∧b=s∧c=t)∨(a=r∧b=t∧c=s)∨(a=s∧b=r∧c=t)∨
       (a=s∧b=t∧c=r)∨(a=t∧b=r∧c=s)∨(a=t∧b=s∧c=r))

theorem sharp_yang_v3_all_permutations:
    ∃ N:ℕ,1≤N∧∀ a b c:ℕ,SharpYangV3Range N a b c→PhysicalTripleSharp (a+b+c) a b c:=by
  obtain ⟨N,hN,H⟩:=v3Sharp_yang_triple
  refine ⟨N,hN,?_⟩
  intro a b c h
  obtain ⟨r,s,t,hr,hrs,hst,hperm⟩:=h
  have HP:=tripleSharp_physical r s t (H r s t hr hrs hst).1
  rcases hperm with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩ <;> subst a <;> subst b <;> subst c
  · exact HP
  · rw [show r+t+s=r+s+t by omega]; exact physical_triple_swap23 HP
  · rw [show s+r+t=r+s+t by omega]; exact physical_triple_swap12 HP
  · rw [show s+t+r=r+s+t by omega]; exact physical_triple_swap23 (physical_triple_swap12 HP)
  · rw [show t+r+s=r+s+t by omega]; exact physical_triple_swap12 (physical_triple_swap23 HP)
  · rw [show t+s+r=r+s+t by omega]; exact physical_triple_swap12 (physical_triple_swap23 (physical_triple_swap12 HP))

theorem sharp_yang_v3_wedge_all_permutations:
    ∃ N:ℕ,1≤N∧∀ a b c:ℕ,SharpYangV3Range N a b c→
      (∀ (x:Form (2*(a+b+c)) (2*a)) (y:Form (2*(a+b+c)) (2*b)),IsUnit x→IsUnit y→
        normSq (wedge x y)≤yang a b c∧(normSq (wedge x y)=yang a b c↔WedgeCommonFrame (t:=c) x y))∧
      (∃ (x:Form (2*(a+b+c)) (2*a)) (y:Form (2*(a+b+c)) (2*b)),IsUnit x∧IsUnit y∧normSq (wedge x y)=yang a b c):=by
  obtain ⟨N,hN,H⟩:=sharp_yang_v3_all_permutations
  refine ⟨N,hN,?_⟩
  intro a b c h
  have H':=triple_to_wedge a b c (physicalSharp_triple a b c (H a b c h))
  refine ⟨H',?_⟩
  let e:=standardFrame (2*(a+b+c))
  let x:=Q (flatTwoForm e) a
  let y:=Q (flatTwoForm e) b
  have hx:IsUnit x:=rigidityFlatUnit e a (by omega)
  have hy:IsUnit y:=rigidityFlatUnit e b (by omega)
  exact ⟨x,y,hx,hy,(H' x y hx hy).2.mpr ⟨e,1,1,by norm_num,by norm_num,fun I=>by simp [x],fun I=>by simp [y]⟩⟩

end YangEvenCuts
