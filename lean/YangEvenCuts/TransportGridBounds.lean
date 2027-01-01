import YangEvenCuts.TransportGrid
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n b c e:ℕ} {m₁ m₂:ℤ} {W₁ W₂ W₃ eps ρ:ℝ}
noncomputable def transportGridR (b:ℕ) (m l:ℤ):ℕ:=((b:ℤ)+transportIntClamp m l).toNat
noncomputable def transportGridT (e:ℕ) (m₁ m₂ l j:ℤ):ℕ:=((e:ℤ)-transportIntClamp m₁ l-transportIntClamp m₂ j).toNat

structure TransportGridData (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (W₁ W₂ W₃ eps ρ:ℝ):Prop where
  window:TransportGridWindow n b c e m₁ m₂ W₁ W₂ W₃ eps
  hw:IsUnit w
  hx:gradeProject (2*n) (2*b) x=x
  hy:gradeProject (2*n) (2*c) y=y
  hz:gradeProject (2*n) (2*e) z=z
  hxC:pairCentralProj (twoFormLower w) (particleR n b) eps x=x
  hyC:pairCentralProj (twoFormLower w) (particleR n c) eps y=y
  hzC:pairCentralProj (twoFormLower w) (particleR n e) eps z=z
  hnx:‖x‖≤1
  hny:‖y‖≤1
  hnz:‖z‖≤1
  hρ:0≤ρ
  hmax:∀ l j, maxVolume (2*n) (2*transportGridR b m₁ l) (2*transportGridR c m₂ j) (2*transportGridT e m₁ m₂ l j)≤
    ρ*Real.sqrt (yang (transportGridR b m₁ l) (transportGridR c m₂ j) (transportGridT e m₁ m₂ l j))

theorem transportGrid_valid_r (H:TransportGridWindow n b c e m₁ m₂ W₁ W₂ W₃ eps) (l j:ℤ):
    (transportGridR b m₁ l:ℤ)=b+transportIntClamp m₁ l ∧
    (transportGridR c m₂ j:ℤ)=c+transportIntClamp m₂ j ∧
    (transportGridT e m₁ m₂ l j:ℤ)=e-transportIntClamp m₁ l-transportIntClamp m₂ j ∧
    transportGridR b m₁ l+transportGridR c m₂ j+transportGridT e m₁ m₂ l j=n ∧
    0<transportGridR b m₁ l ∧ 0<transportGridR c m₂ j ∧ 0<transportGridT e m₁ m₂ l j:=by
  obtain ⟨hr,hs,ht,hn,hr0,hs0,ht0⟩:=transport_grid_valid H l j
  unfold transportGridR transportGridT
  have heq:(e:ℤ)-transportIntClamp m₁ l-transportIntClamp m₂ j=
      (e:ℤ)+(-transportIntClamp m₁ l-transportIntClamp m₂ j):=by ring
  rw [heq]
  exact ⟨hr,hs,by omega,hn,hr0,hs0,ht0⟩

attribute [local irreducible] transportVolumeLinear transportVolumeSymbol transportShift transportP twoFormLower gradeProject pairCentralProj in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem transportGrid_bound (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρ)
    (l j:ℤ) (f:TransportSymbol) (M:ℝ) (hf:TransportFourierCost (transportBox eps) f M):
    ‖transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ l j f‖≤ρ*M:=by
  let r:=transportGridR b m₁ l
  let s:=transportGridR c m₂ j
  let t:=transportGridT e m₁ m₂ l j
  let k:=transportIntClamp m₁ l
  let q:=transportIntClamp m₂ j
  let h:=-k-q
  have ⟨hr,hs,ht,hn,hr0,hs0,ht0⟩:=transportGrid_valid_r H.window l j
  have hmax:=H.hmax l j
  unfold transportGrid
  dsimp only
  have heq:(e:ℤ)+(-k-q)=(e:ℤ)-k-q:=by ring
  change ‖transportVolumeLinear (twoFormLower w) (twoFormLower w) (twoFormLower w)
    (transportShift (transportP w (particleR n b)) k) (transportShift (transportP w (particleR n c)) q)
    (transportShift (transportP w (particleR n e)) h) x y z (particleR n b) (particleR n c) (particleR n e)
    (Real.sqrt (yang r s (((e:ℤ)+h).toNat))) f‖≤_
  rw [show (e:ℤ)+h=(e:ℤ)-k-q from heq]
  rw [transportVolumeLinear_apply]
  refine @transportVolumeSymbol_cost_bound (2*n) (twoFormLower w) (twoFormLower w) (twoFormLower w) _ _ _ x y z
    (particleR n b) (particleR n c) (particleR n e) _ eps H.window.hwb.heps H.window.hwb.heps1 H.hxC H.hyC H.hzC f M hf ρ H.hρ ?_
  intro u
  obtain ⟨u,v⟩:=u
  exact transport_physical_character_bound w (particleR n b) (particleR n c) (particleR n e)
    (Real.sqrt (yang r s t)) ρ k q h hr hs (by omega:t=(e:ℤ)+h)
    (by omega) (by omega) (by omega) x y z H.hx H.hy H.hz H.hnx H.hny H.hnz (Real.sqrt_pos.2 (yang_pos _ _ _)) H.hρ hmax u v
end
end YangEvenCuts
