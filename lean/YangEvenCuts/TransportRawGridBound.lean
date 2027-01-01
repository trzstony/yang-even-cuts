import YangEvenCuts.TransportRawGrid
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
variable {n r s t:ℕ} {m₁ m₂:ℤ} {W₁ W₂ W₃ eps ρ:ℝ}

theorem transport_raw_grid_degrees (H:TransportGridWindow n r s t m₁ m₂ W₁ W₂ W₃ eps)
    (p:ℤ×ℤ) (h₁:|(p.1:ℝ)|≤W₁) (h₂:|(p.2:ℝ)|≤W₂) (h₃:|(p.1:ℝ)+(p.2:ℝ)|≤W₃):
    let d:=transportCentersToNat r s t p
    (d.1:ℤ)=r+p.1 ∧ (d.2.1:ℤ)=s+p.2 ∧ (d.2.2:ℤ)=t-p.1-p.2 ∧
    d.1+d.2.1+d.2.2=n ∧ 0<d.1 ∧ 0<d.2.1 ∧ 0<d.2.2:=by
  dsimp only
  have hh:|(((-p.1-p.2):ℤ):ℝ)|≤W₃:=by
    push_cast
    rw [show -(p.1:ℝ)-(p.2:ℝ)= -((p.1:ℝ)+(p.2:ℝ)) by ring,abs_neg]
    exact h₃
  have hr:=transport_grid_shift_valid n r H.hb H.hbn W₁ eps H.hwb p.1 h₁
  have hs:=transport_grid_shift_valid n s H.hc H.hcn W₂ eps H.hwc p.2 h₂
  have ht:=transport_grid_shift_valid n t H.he H.hen W₃ eps H.hwe (-p.1-p.2) hh
  unfold transportCentersToNat
  dsimp only
  have hr':(((r:ℤ)+p.1).toNat:ℤ)=r+p.1:=Int.toNat_of_nonneg (by omega)
  have hs':(((s:ℤ)+p.2).toNat:ℤ)=s+p.2:=Int.toNat_of_nonneg (by omega)
  have ht':(((t:ℤ)-p.1-p.2).toNat:ℤ)=t-p.1-p.2:=Int.toNat_of_nonneg (by omega)
  have hn:=H.hn
  exact ⟨hr',hs',ht',by omega,by omega,by omega,by omega⟩

attribute [local irreducible] transportVolumeLinear transportVolumeSymbol transportShift transportP twoFormLower gradeProject pairCentralProj in
theorem transport_raw_grid_bound (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z r s t m₁ m₂ W₁ W₂ W₃ eps ρ)
    (p:ℤ×ℤ) (h₁:|(p.1:ℝ)|≤W₁) (h₂:|(p.2:ℝ)|≤W₂) (h₃:|(p.1:ℝ)+(p.2:ℝ)|≤W₃)
    (f:TransportSymbol) (M:ℝ) (hf:TransportFourierCost (transportBox eps) f M)
    (hmax:let d:=transportCentersToNat r s t p
      maxVolume (2*n) (2*d.1) (2*d.2.1) (2*d.2.2)≤ρ*Real.sqrt (yang d.1 d.2.1 d.2.2)):
    ‖transportRawGrid w x y z r s t p f‖≤ρ*M:=by
  let d:=transportCentersToNat r s t p
  obtain ⟨hr,hs,ht,hn,hr0,hs0,ht0⟩:=transport_raw_grid_degrees H.window p h₁ h₂ h₃
  change (d.1:ℤ)=r+p.1 at hr
  change (d.2.1:ℤ)=s+p.2 at hs
  change (d.2.2:ℤ)=t-p.1-p.2 at ht
  change d.1+d.2.1+d.2.2=n at hn
  have hrd:d.1≤n:=by omega
  have hsd:d.2.1≤n:=by omega
  have htd:d.2.2≤n:=by omega
  unfold transportRawGrid
  dsimp only
  rw [transportVolumeLinear_apply]
  refine @transportVolumeSymbol_cost_bound (2*n) (twoFormLower w) (twoFormLower w) (twoFormLower w) _ _ _ x y z
    (particleR n r) (particleR n s) (particleR n t) _ eps H.window.hwb.heps H.window.hwb.heps1 H.hxC H.hyC H.hzC f M hf ρ H.hρ ?_
  intro u
  obtain ⟨u,v⟩:=u
  exact transport_physical_character_bound w (particleR n r) (particleR n s) (particleR n t)
    (Real.sqrt (yang d.1 d.2.1 d.2.2)) ρ p.1 p.2 (-p.1-p.2) hr hs (by omega:(d.2.2:ℤ)=t+(-p.1-p.2))
    hrd hsd htd x y z H.hx H.hy H.hz H.hnx H.hny H.hnz
    (Real.sqrt_pos.2 (yang_pos _ _ _)) H.hρ hmax u v

theorem transport_truncated_grid_bound (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z r s t m₁ m₂ W₁ W₂ W₃ eps ρ)
    (K:ℝ) (hW₁:3*K*Real.sqrt (particleR n r)≤W₁) (hW₂:3*K*Real.sqrt (particleR n s)≤W₂)
    (hW₃:3*K*Real.sqrt (particleR n t)≤W₃)
    (p:ℤ×ℤ) (f:TransportSymbol) (hf:TransportFourierCost (transportBox eps) f 1)
    (hmax:∀ p:ℤ×ℤ, transportAllowed n r s t K 3 p →
      let d:=transportCentersToNat r s t p
      maxVolume (2*n) (2*d.1) (2*d.2.1) (2*d.2.2)≤ρ*Real.sqrt (yang d.1 d.2.1 d.2.2)):
    ‖transportTruncatedGrid w x y z r s t K f p‖≤ρ:=by
  classical
  unfold transportTruncatedGrid
  split_ifs with hp
  · exact (transport_raw_grid_bound w x y z H p (hp.1.trans hW₁) (hp.2.1.trans hW₂)
      (hp.2.2.trans hW₃) f 1 hf (hmax p hp)).trans_eq (mul_one _)
  · simpa using H.hρ
end YangEvenCuts
