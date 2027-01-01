import YangEvenCuts.RigidityFrameBridge
import YangEvenCuts.RigidityHigherPhysical
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityPaired_fixed (p:ℕ) (x:PlaneFock n) (hx:sectorPairedSupport p x):rigidityPaired x=x:=by
  apply rigidityIndex_fixed 0
  intro S hS
  obtain ⟨I,_,rfl⟩:=hx S hS
  rw [subsetSingles_paired,Finset.card_empty,mul_zero]

theorem rigidityPaired_smul (a:ℂ) (x:PlaneFock n):
    rigidityPaired (a • x)=a • rigidityPaired x:=rigidityIndex_smul 0 a x

theorem rigidityPaired_sub (x y:PlaneFock n):
    rigidityPaired (x-y)=rigidityPaired x-rigidityPaired y:=rigidityIndex_sub 0 x y

theorem rigidityOff_norm_le (x:PlaneFock n):‖rigidityOff x‖≤‖x‖:=by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith only [rigiditySplit_norm x,sq_nonneg ‖rigidityPaired x‖]

theorem rigidityOff_sub (x y:PlaneFock n):rigidityOff (x-y)=rigidityOff x-rigidityOff y:=by
  unfold rigidityOff
  rw [rigidityPaired_sub]
  abel

theorem rigidity_reference_close (p:ℕ) (x R:PlaneFock n) (hx:sectorGradeSupport p x) (hR:sectorPairedSupport p R) (ξ:ℂ) (η:ℝ)
    (H:‖x-ξ • R‖≤η):
    ‖rigidityPaired x-ξ • R‖≤η∧‖rigidityOff x‖≤η:=by
  have hPR:rigidityPaired (ξ • R)=ξ • R:=by rw [rigidityPaired_smul,rigidityPaired_fixed p R hR]
  have H1:=rigidityIndex_norm_le p 0 (x-ξ • R) (rigidityGrade_sub p _ _ hx (rigidityGrade_smul p ξ R (sectorPairedSupport_grade p R hR)))
  change ‖rigidityPaired (x-ξ • R)‖≤_ at H1
  rw [rigidityPaired_sub,hPR] at H1
  have H2:=rigidityOff_norm_le (x-ξ • R)
  rw [rigidityOff_sub,show rigidityOff (ξ • R)=0 by unfold rigidityOff; rw [hPR,sub_self],sub_zero] at H2
  exact ⟨H1.trans H,H2.trans H⟩

theorem rigidity_all_coordinate (C₀ η:ℝ) (hC₀:0<C₀) (hη:0<η):
    ∃ N:ℕ,1≤N∧∀ r s t:ℕ,N ≤ r → r ≤ s → s ≤ t →(s:ℝ)≤ C₀*(r:ℝ)^2→
      let n:=r+s+t
      ∀ (x:HilbertForm (2*n) (2*r)) (y:HilbertForm (2*n) (2*s)) (z:HilbertForm (2*n) (2*t)),
        ‖x‖=1→‖y‖=1→‖z‖=1→
        volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*n) (2*r) (2*s) (2*t):ℂ)→
        ∃ (e:Frame (2*n)) (w:Fin n→ℝ) (ξ:ℂ),
          let X:=frameExteriorMap (inverseModeFrame e) (gradeEmbed (WithLp.ofLp x))
          let Y:=frameExteriorMap (inverseModeFrame e) (gradeEmbed (WithLp.ofLp y))
          let Z:=frameExteriorMap (inverseModeFrame e) (gradeEmbed (WithLp.ofLp z))
          (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ ‖ξ‖=1 ∧
          (r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) w≤η ∧
          sectorGradeSupport r X∧sectorGradeSupport s Y∧sectorGradeSupport t Z∧
          ‖X‖=1∧‖Y‖=1∧‖Z‖=1∧‖fullVolume X Y Z‖=maxVolume (2*n) (2*r) (2*s) (2*t)∧
          ‖X-ξ • subsetQ w r‖≤η ∧
          ‖rigidityPaired X-ξ • subsetQ w r‖≤η ∧ ‖rigidityOff X‖≤η ∧
          (∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (w i))) (r-1)) (gradeEmbed u)) (rigidityOff X)=0):=by
  obtain ⟨N,hN,H⟩:=subset_tangent_eventual_all C₀ η hC₀ hη
  refine ⟨N,hN,?_⟩
  intro r s t hr hrs hst hsC
  try dsimp only
  intro x y z hx hy hz hv
  let n:=r+s+t
  obtain ⟨x₀,y₀,z₀,e,w,v,ξ,hx0,hy0,hz0,hgx,hgy,hgz,hvol,hw,hv1,hve,hdev,hξ,hclose,hα,htan,hsector,hxeq,hyeq,hzeq⟩:=
    H r s t hr hrs hst hsC x y z hx hy hz hv
  let X:=frameExteriorMap (inverseModeFrame e) x₀
  let Y:=frameExteriorMap (inverseModeFrame e) y₀
  let Z:=frameExteriorMap (inverseModeFrame e) z₀
  have hxg:sectorGradeSupport r x₀:=by
    rw [hxeq]
    intro S hS
    by_contra H; exact hS (gradeEmbed_support _ _ H)
  have hyg:sectorGradeSupport s y₀:=by
    rw [hyeq]
    intro S hS
    by_contra H; exact hS (gradeEmbed_support _ _ H)
  have hzg:sectorGradeSupport t z₀:=by
    rw [hzeq]
    intro S hS
    by_contra H; exact hS (gradeEmbed_support _ _ H)
  have hXg:=rigidityFrame_grade r (inverseModeFrame e) x₀ hxg
  have hYg:=rigidityFrame_grade s (inverseModeFrame e) y₀ hyg
  have hZg:=rigidityFrame_grade t (inverseModeFrame e) z₀ hzg
  have hX:‖X‖=1:=by unfold X; rw [frameExteriorMap_norm,hx0]
  have hY:‖Y‖=1:=by unfold Y; rw [frameExteriorMap_norm,hy0]
  have hZ:‖Z‖=1:=by unfold Z; rw [frameExteriorMap_norm,hz0]
  have hV:‖fullVolume X Y Z‖=maxVolume (2*n) (2*r) (2*s) (2*t):=by
    unfold X Y Z
    rw [rigidityFrame_volume r s t rfl (inverseModeFrame e) x₀ y₀ z₀ hxg hyg hzg,hvol,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (maxVolume_pos r s t)]
  have hRef:frameExteriorMap (inverseModeFrame e) (gradeEmbed (Q v r))=subsetQ w r:=by rw [hve,subset_frame_Q,rigidityFrame_reverse]
  have hXC:‖X-ξ • subsetQ w r‖≤η:=by
    rw [←hRef,←map_smul,←map_sub,frameExteriorMap_norm]
    exact hclose
  have hPair:=rigiditySubsetQ_paired w r
  obtain ⟨hPclose,hOff⟩:=rigidity_reference_close r X (subsetQ w r) hXg hPair ξ η hXC
  have ht:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (w i))) (r-1)) (gradeEmbed u))
      (X-(Inner.inner ℂ (gradeEmbed (Q v r)) x₀) • subsetQ w r)=0:=by
    intro u
    rw [←frameExteriorMap_inner e, map_sub,map_smul,inverseModeFrame_inverse e x₀,←subset_frame_Q,←hve,frameExteriorMap_wedge,
      ←frameExteriorForm_embed,show frameExteriorMap e (subsetPowerF (inversePairForm (fun i=>Real.sqrt (w i))) (r-1))=subsetPowerF v (r-1) by
        unfold subsetPowerF; rw [←inverseFrame_twoPower_embed,←hve]]
    exact htan (frameExteriorForm e u)
  have hOffT:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (w i))) (r-1)) (gradeEmbed u))
      (rigidityOff X)=0:=by
    intro u
    have HH:=ht (fun I=>if (subsetSingles I.val).card=0 then 0 else u I)
    -- use the full singles mask partition; prove via projection cancellation with u of grade 2
    have HE:rigidityOff X= X-rigidityIndex 0 X:=rfl
    rw [HE,inner_sub_right,←rigidityIndex_inner_self,rigidityIndex_wedge 0 (r-1) _ _ (rigidityPower_paired_support _ _),rigidityIndex_embed 0 2]
    have Ht1:=ht u
    have Ht2:=ht (fun I=>if (subsetSingles I.val).card=2*0 then u I else 0)
    rw [inner_sub_right,inner_smul_right] at Ht1 Ht2
    have Hq:Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (w i))) (r-1)) (gradeEmbed u)) (subsetQ w r)=
      Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (w i))) (r-1))
        (gradeEmbed (fun I=>if (subsetSingles I.val).card=2*0 then u I else 0))) (subsetQ w r):=by
      conv_lhs=>rw [←rigidityPaired_fixed r (subsetQ w r) hPair]
      unfold rigidityPaired
      rw [←rigidityIndex_inner_self,rigidityIndex_wedge 0 (r-1) _ _ (rigidityPower_paired_support _ _),rigidityIndex_embed 0 2]
    rw [Hq] at Ht1
    exact sub_eq_zero.mpr ((sub_eq_zero.mp Ht1).trans (sub_eq_zero.mp Ht2).symm)
  refine ⟨e,w,ξ,?_⟩
  try dsimp only
  rw [←hxeq,←hyeq,←hzeq]
  exact ⟨fun i=>(hw.1 i).1,hw.2,hξ,hdev,hXg,hYg,hZg,hX,hY,hZ,hV,hXC,hPclose,hOff,hOffT⟩

end YangEvenCuts
