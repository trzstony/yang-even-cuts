import YangEvenCuts.SharpYangWedge
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000

def PhysicalCommonFrame {n:ℕ} (a b c:ℕ) (x y z:PlaneFock n):Prop:=
    ∃ e:Frame (2*n),∃ u v w:ℂ,‖u‖=1∧‖v‖=1∧‖w‖=1∧
      x=u • gradeEmbed (Q (flatTwoForm e) a)∧y=v • gradeEmbed (Q (flatTwoForm e) b)∧z=w • gradeEmbed (Q (flatTwoForm e) c)

def PhysicalTripleSharp (n a b c:ℕ):Prop:=
    ∀ x y z:PlaneFock n,sectorGradeSupport a x→sectorGradeSupport b y→sectorGradeSupport c z→
      ‖x‖=1→‖y‖=1→‖z‖=1→‖fullVolume x y z‖^2≤yang a b c∧
        (‖fullVolume x y z‖^2=yang a b c↔PhysicalCommonFrame a b c x y z)

theorem physical_triple_swap12 {n a b c:ℕ} (H:PhysicalTripleSharp n a b c):PhysicalTripleSharp n b a c:=by
  intro x y z hx hy hz hx1 hy1 hz1
  rw [sector_fullVolume_swap12 _ _ _ (sectorGradeSupport_even b x hx),←yang_swap₁₂ a b c]
  obtain ⟨H1,H2⟩:=H y x z hy hx hz hy1 hx1 hz1
  refine ⟨H1,H2.trans ?_⟩
  constructor
  · rintro ⟨e,u,v,w,hu,hv,hw,hY,hX,hZ⟩
    exact ⟨e,v,u,w,hv,hu,hw,hX,hY,hZ⟩
  · rintro ⟨e,u,v,w,hu,hv,hw,hX,hY,hZ⟩
    exact ⟨e,v,u,w,hv,hu,hw,hY,hX,hZ⟩

theorem physical_triple_swap23 {n a b c:ℕ} (H:PhysicalTripleSharp n a b c):PhysicalTripleSharp n a c b:=by
  intro x y z hx hy hz hx1 hy1 hz1
  rw [sector_fullVolume_swap23 _ _ _ (sectorGradeSupport_even c y hy),←yang_swap₂₃ a b c]
  obtain ⟨H1,H2⟩:=H x z y hx hz hy hx1 hz1 hy1
  refine ⟨H1,H2.trans ?_⟩
  constructor
  · rintro ⟨e,u,v,w,hu,hv,hw,hX,hZ,hY⟩
    exact ⟨e,u,w,v,hu,hw,hv,hX,hY,hZ⟩
  · rintro ⟨e,u,v,w,hu,hv,hw,hX,hY,hZ⟩
    exact ⟨e,u,w,v,hu,hw,hv,hX,hZ,hY⟩

theorem tripleSharp_physical (r s t:ℕ)
    (H:∀ (x:Form (2*(r+s+t)) (2*r)) (y:Form (2*(r+s+t)) (2*s)) (z:Form (2*(r+s+t)) (2*t)),
      IsUnit x→IsUnit y→IsUnit z→‖volume3 x y z‖^2≤yang r s t ∧
        (‖volume3 x y z‖^2=yang r s t↔CommonFrame x y z)):
    PhysicalTripleSharp (r+s+t) r s t:=by
  intro x y z hx hy hz hx1 hy1 hz1
  obtain ⟨X,rfl⟩:∃ u:Form (2*(r+s+t)) (2*r),gradeEmbed u=x:=(stringGrade_mem r x).mp ((rigidity_stringGrade_iff r x).mpr hx)
  obtain ⟨Y,rfl⟩:∃ u:Form (2*(r+s+t)) (2*s),gradeEmbed u=y:=(stringGrade_mem s y).mp ((rigidity_stringGrade_iff s y).mpr hy)
  obtain ⟨Z,rfl⟩:∃ u:Form (2*(r+s+t)) (2*t),gradeEmbed u=z:=(stringGrade_mem t z).mp ((rigidity_stringGrade_iff t z).mpr hz)
  have hX:IsUnit X:=by unfold IsUnit; rw [←gradeEmbed_norm,hx1,one_pow]
  have hY:IsUnit Y:=by unfold IsUnit; rw [←gradeEmbed_norm,hy1,one_pow]
  have hZ:IsUnit Z:=by unfold IsUnit; rw [←gradeEmbed_norm,hz1,one_pow]
  rw [←volume3_fullVolume]
  obtain ⟨H1,H2⟩:=H X Y Z hX hY hZ
  refine ⟨H1,H2.trans ?_⟩
  constructor
  · rintro ⟨e,u,v,w,hu,hv,hw,_,_,_,hX,hY,hZ⟩
    exact ⟨e,u,v,w,hu,hv,hw,by rw [←gradeEmbed_smul]; exact congrArg gradeEmbed (funext hX),
      by rw [←gradeEmbed_smul]; exact congrArg gradeEmbed (funext hY),by rw [←gradeEmbed_smul]; exact congrArg gradeEmbed (funext hZ)⟩
  · rintro ⟨e,u,v,w,hu,hv,hw,hX,hY,hZ⟩
    rw [←gradeEmbed_smul] at hX hY hZ
    exact ⟨e,u,v,w,hu,hv,hw,rigidityFlatPower_pos e r (by omega),rigidityFlatPower_pos e s (by omega),rigidityFlatPower_pos e t (by omega),
      fun I=>congrFun (gradeEmbed_injective hX) I,fun I=>congrFun (gradeEmbed_injective hY) I,fun I=>congrFun (gradeEmbed_injective hZ) I⟩

def SharpYangRange (C:ℝ) (N a b c:ℕ):Prop:=
   ∃ r s t:ℕ,N ≤ r∧r ≤ s∧s ≤ t∧(s:ℝ)≤ C*(r:ℝ)^2∧
     ((a=r∧b=s∧c=t)∨(a=r∧b=t∧c=s)∨(a=s∧b=r∧c=t)∨
       (a=s∧b=t∧c=r)∨(a=t∧b=r∧c=s)∨(a=t∧b=s∧c=r))

theorem sharp_yang_all_permutations (C:ℝ) (hC:0<C):
    ∃ N:ℕ,1≤N∧∀ a b c:ℕ,SharpYangRange C N a b c→PhysicalTripleSharp (a+b+c) a b c:=by
  obtain ⟨N,hN,H⟩:=sharp_yang_triple C hC
  refine ⟨N,hN,?_⟩
  intro a b c h
  obtain ⟨r,s,t,hr,hrs,hst,hSC,hperm⟩:=h
  have HP:=tripleSharp_physical r s t (H r s t hr hrs hst hSC).1
  rcases hperm with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩ <;> subst a <;> subst b <;> subst c
  · exact HP
  · rw [show r+t+s=r+s+t by omega]; exact physical_triple_swap23 HP
  · rw [show s+r+t=r+s+t by omega]; exact physical_triple_swap12 HP
  · rw [show s+t+r=r+s+t by omega]; exact physical_triple_swap23 (physical_triple_swap12 HP)
  · rw [show t+r+s=r+s+t by omega]; exact physical_triple_swap12 (physical_triple_swap23 HP)
  · rw [show t+s+r=r+s+t by omega]; exact physical_triple_swap12 (physical_triple_swap23 (physical_triple_swap12 HP))

end YangEvenCuts

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000

theorem physicalSharp_triple (a b c:ℕ) (H:PhysicalTripleSharp (a+b+c) a b c):
    ∀ (x:Form (2*(a+b+c)) (2*a)) (y:Form (2*(a+b+c)) (2*b)) (z:Form (2*(a+b+c)) (2*c)),
      IsUnit x→IsUnit y→IsUnit z→‖volume3 x y z‖^2≤yang a b c∧
        (‖volume3 x y z‖^2=yang a b c↔CommonFrame x y z):=by
  intro x y z hx hy hz
  have hg (p:ℕ) (u:Form (2*(a+b+c)) (2*p)):sectorGradeSupport p (gradeEmbed u):=by
    intro S hS; by_contra H'; exact hS (gradeEmbed_support u S H')
  have hn (p:ℕ) (u:Form (2*(a+b+c)) (2*p)) (hu:IsUnit u):‖gradeEmbed u‖=1:=by
    have HH:=gradeEmbed_norm u
    unfold IsUnit at hu
    rw [hu] at HH
    nlinarith [norm_nonneg (gradeEmbed u)]
  obtain ⟨H1,H2⟩:=H (gradeEmbed x) (gradeEmbed y) (gradeEmbed z) (hg _ _) (hg _ _) (hg _ _) (hn _ _ hx) (hn _ _ hy) (hn _ _ hz)
  rw [volume3_fullVolume]
  refine ⟨H1,H2.trans ?_⟩
  constructor
  · rintro ⟨e,u,v,w,hu,hv,hw,hX,hY,hZ⟩
    rw [←gradeEmbed_smul] at hX hY hZ
    exact ⟨e,u,v,w,hu,hv,hw,rigidityFlatPower_pos e a (by omega),rigidityFlatPower_pos e b (by omega),rigidityFlatPower_pos e c (by omega),
      fun I=>congrFun (gradeEmbed_injective hX) I,fun I=>congrFun (gradeEmbed_injective hY) I,fun I=>congrFun (gradeEmbed_injective hZ) I⟩
  · rintro ⟨e,u,v,w,hu,hv,hw,_,_,_,hX,hY,hZ⟩
    exact ⟨e,u,v,w,hu,hv,hw,by rw [←gradeEmbed_smul]; exact congrArg gradeEmbed (funext hX),
      by rw [←gradeEmbed_smul]; exact congrArg gradeEmbed (funext hY),by rw [←gradeEmbed_smul]; exact congrArg gradeEmbed (funext hZ)⟩

theorem sharp_yang_wedge_all_permutations (C:ℝ) (hC:0<C):
    ∃ N:ℕ,1≤N∧∀ a b c:ℕ,SharpYangRange C N a b c→
      (∀ (x:Form (2*(a+b+c)) (2*a)) (y:Form (2*(a+b+c)) (2*b)),IsUnit x→IsUnit y→
        normSq (wedge x y)≤yang a b c∧(normSq (wedge x y)=yang a b c↔WedgeCommonFrame (t:=c) x y))∧
      (∃ (x:Form (2*(a+b+c)) (2*a)) (y:Form (2*(a+b+c)) (2*b)),IsUnit x∧IsUnit y∧normSq (wedge x y)=yang a b c):=by
  obtain ⟨N,hN,H⟩:=sharp_yang_all_permutations C hC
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
