import YangEvenCuts.TransportGridBounds
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n b c e:ℕ} {m₁ m₂:ℤ} {W₁ W₂ W₃ eps ρ:ℝ}

theorem transportGridR_succ (b:ℕ) (m l:ℤ) (hl : -m ≤ l) (hl' : l < m)
    (h0:0≤(b:ℤ)+l):
    transportGridR b m (l+1)=transportGridR b m l+1:=by
  unfold transportGridR
  rw [transportIntClamp_eq m l hl hl'.le,transportIntClamp_eq m (l+1) (by omega) (by omega)]
  omega

theorem transportGridT_succ_first (e:ℕ) (m₁ m₂ l j:ℤ) (hl : -m₁ ≤ l) (hl' : l < m₁)
    (h0:0<(e:ℤ)-l-transportIntClamp m₂ j):
    transportGridT e m₁ m₂ (l+1) j+1=transportGridT e m₁ m₂ l j:=by
  unfold transportGridT
  rw [transportIntClamp_eq m₁ l hl hl'.le,transportIntClamp_eq m₁ (l+1) (by omega) (by omega)]
  omega

theorem transportGridT_succ_second (e:ℕ) (m₁ m₂ l j:ℤ) (hj : -m₂ ≤ j) (hj' : j < m₂)
    (h0:0<(e:ℤ)-transportIntClamp m₁ l-j):
    transportGridT e m₁ m₂ l (j+1)+1=transportGridT e m₁ m₂ l j:=by
  unfold transportGridT
  rw [transportIntClamp_eq m₂ j hj hj'.le,transportIntClamp_eq m₂ (j+1) (by omega) (by omega)]
  omega

attribute [local irreducible] transportVolumeLinear transportVolumeSymbol transportShift transportP twoFormLower gradeProject pairCentralProj in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem transportGrid_edge_first (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρ)
    (l j:ℤ) (hl : -m₁ ≤ l) (hl' : l < m₁):
    TransportEdgeHyp (transportBox eps) (fun p=>(p.1:ℂ))
      (transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ l j)
      (transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ (l+1) j)
      ρ (ρ*(752*W₁*Real.sqrt eps/particleR n b+752*W₃*Real.sqrt eps/particleR n e)):=by
  let q:=transportIntClamp m₂ j
  let h:=-l-q-1
  let r:=transportGridR b m₁ l
  let s:=transportGridR c m₂ j
  let t:=transportGridT e m₁ m₂ (l+1) j
  obtain ⟨hr,hs,ht,hn,hr0,hs0,ht0⟩:=transportGrid_valid_r H.window l j
  obtain ⟨hr',hs',ht',hn',hr0',hs0',ht0'⟩:=transportGrid_valid_r H.window (l+1) j
  rw [transportIntClamp_eq m₁ l hl hl'.le] at hr ht
  rw [transportIntClamp_eq m₁ (l+1) (by omega) (by omega)] at hr' ht'
  have heqR:transportGridR b m₁ (l+1)=r+1:=transportGridR_succ b m₁ l hl hl' (by omega)
  have heqT:transportGridT e m₁ m₂ l j=t+1:=(transportGridT_succ_first e m₁ m₂ l j hl hl' (by omega)).symm
  have hn0:n=r+s+t+1:=by omega
  have hlW:|(l:ℝ)|≤W₁:=(abs_le.mpr ⟨by exact_mod_cast hl,by exact_mod_cast hl'.le⟩).trans H.window.hmW₁
  have hq:=transportIntClamp_abs m₂ H.window.hm₂ j
  have hhW:|(h:ℝ)|≤W₃:=by
    have hla:|(l:ℝ)|≤m₁:=abs_le.mpr ⟨by exact_mod_cast hl,by exact_mod_cast hl'.le⟩
    have hq' : |(q:ℝ)|≤m₂:=hq
    unfold h
    push_cast
    have h₁:=abs_sub (-(l:ℝ)) (q:ℝ)
    rw [abs_neg] at h₁
    have h₂:=abs_sub (-(l:ℝ)-(q:ℝ)) (1:ℝ)
    rw [abs_one] at h₂
    linarith [H.window.hmW₃]
  have hmax:=H.hmax l j
  have hmax':=H.hmax (l+1) j
  rw [heqT] at hmax
  rw [heqR] at hmax'
  have hd:=transport_actual_edge_first w H.hw hn0 H.window.hb H.window.hbn H.window.he H.window.hen l q h
    (show (r:ℤ)=b+l from hr) (show (s:ℤ)=c+q from hs) (show (t:ℤ)=e+h by omega)
    W₁ W₃ eps H.window.hwb H.window.hwe hlW hhW x y z H.hx H.hy H.hz H.hxC H.hyC H.hzC H.hnx H.hny H.hnz ρ H.hρ hmax hmax'
  unfold transportGrid
  dsimp only
  rw [transportIntClamp_eq m₁ l hl hl'.le,transportIntClamp_eq m₁ (l+1) (by omega) (by omega)]
  have eR:((b:ℤ)+l+1).toNat=r+1:=by omega
  have eT:((e:ℤ)+(-l-q)).toNat=t+1:=by omega
  have eR0:((b:ℤ)+l).toNat=r:=by omega
  have eS:((c:ℤ)+q).toNat=s:=by omega
  have eT0:((e:ℤ)+(-(l+1)-q)).toNat=t:=by omega
  have eH:-l-q=h+1:=by omega
  have eH0:-(l+1)-q=h:=by omega
  change TransportEdgeHyp _ _ (transportVolumeLinear (twoFormLower w) (twoFormLower w) (twoFormLower w)
    (transportShift (transportP w (particleR n b)) l) (transportShift (transportP w (particleR n c)) q)
    (transportShift (transportP w (particleR n e)) (-l-q)) x y z _ _ _ (Real.sqrt (yang (((b:ℤ)+l).toNat) (((c:ℤ)+q).toNat) (((e:ℤ)+(-l-q)).toNat))))
    (transportVolumeLinear (twoFormLower w) (twoFormLower w) (twoFormLower w)
    (transportShift (transportP w (particleR n b)) (l+1)) (transportShift (transportP w (particleR n c)) q)
    (transportShift (transportP w (particleR n e)) (-(l+1)-q)) x y z _ _ _ (Real.sqrt (yang (((b:ℤ)+(l+1)).toNat) (((c:ℤ)+q).toNat) (((e:ℤ)+(-(l+1)-q)).toNat)))) _ _
  rw [eR0,eS,eT,eT0,show ((b:ℤ)+(l+1)).toNat=r+1 by omega,eH,eH0]
  exact hd
attribute [local irreducible] transportVolumeLinear transportVolumeSymbol transportShift transportP twoFormLower gradeProject pairCentralProj in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem transportGrid_edge_second (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρ)
    (l j:ℤ) (hj : -m₂ ≤ j) (hj' : j < m₂):
    TransportEdgeHyp (transportBox eps) (fun p=>(p.2:ℂ))
      (transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ l j)
      (transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ l (j+1))
      ρ (ρ*(752*W₂*Real.sqrt eps/particleR n c+752*W₃*Real.sqrt eps/particleR n e)):=by
  let k:=transportIntClamp m₁ l
  let h:=-k-j-1
  let r:=transportGridR b m₁ l
  let s:=transportGridR c m₂ j
  let t:=transportGridT e m₁ m₂ l (j+1)
  obtain ⟨hr,hs,ht,hn,hr0,hs0,ht0⟩:=transportGrid_valid_r H.window l j
  obtain ⟨hr',hs',ht',hn',hr0',hs0',ht0'⟩:=transportGrid_valid_r H.window l (j+1)
  rw [transportIntClamp_eq m₂ j hj hj'.le] at hs ht
  rw [transportIntClamp_eq m₂ (j+1) (by omega) (by omega)] at hs' ht'
  have heqS:transportGridR c m₂ (j+1)=s+1:=transportGridR_succ c m₂ j hj hj' (by omega)
  have heqT:transportGridT e m₁ m₂ l j=t+1:=(transportGridT_succ_second e m₁ m₂ l j hj hj' (by omega)).symm
  have hn0:n=r+s+t+1:=by omega
  have hjW:|(j:ℝ)|≤W₂:=(abs_le.mpr ⟨by exact_mod_cast hj,by exact_mod_cast hj'.le⟩).trans H.window.hmW₂
  have hk:=transportIntClamp_abs m₁ H.window.hm₁ l
  have hhW:|(h:ℝ)|≤W₃:=by
    have hja:|(j:ℝ)|≤m₂:=abs_le.mpr ⟨by exact_mod_cast hj,by exact_mod_cast hj'.le⟩
    have hk' : |(k:ℝ)|≤m₁:=hk
    unfold h
    push_cast
    have h₁:=abs_sub (-(k:ℝ)) (j:ℝ)
    rw [abs_neg] at h₁
    have h₂:=abs_sub (-(k:ℝ)-(j:ℝ)) (1:ℝ)
    rw [abs_one] at h₂
    linarith [H.window.hmW₃]
  have hmax:=H.hmax l j
  have hmax':=H.hmax l (j+1)
  rw [heqT] at hmax
  rw [heqS] at hmax'
  have hd:=transport_actual_edge_second w H.hw hn0 H.window.hc H.window.hcn H.window.he H.window.hen k j h
    (show (r:ℤ)=b+k from hr) (show (s:ℤ)=c+j from hs) (show (t:ℤ)=e+h by omega)
    W₂ W₃ eps H.window.hwc H.window.hwe hjW hhW x y z H.hx H.hy H.hz H.hxC H.hyC H.hzC H.hnx H.hny H.hnz ρ H.hρ hmax hmax'
  unfold transportGrid
  dsimp only
  rw [transportIntClamp_eq m₂ j hj hj'.le,transportIntClamp_eq m₂ (j+1) (by omega) (by omega)]
  have eS:((c:ℤ)+j+1).toNat=s+1:=by omega
  have eT:((e:ℤ)+(-k-j)).toNat=t+1:=by omega
  have eS0:((c:ℤ)+j).toNat=s:=by omega
  have eR:((b:ℤ)+k).toNat=r:=by omega
  have eT0:((e:ℤ)+(-k-(j+1))).toNat=t:=by omega
  have eH:-k-j=h+1:=by omega
  have eH0:-k-(j+1)=h:=by omega
  change TransportEdgeHyp _ _ (transportVolumeLinear (twoFormLower w) (twoFormLower w) (twoFormLower w)
    (transportShift (transportP w (particleR n b)) k) (transportShift (transportP w (particleR n c)) j)
    (transportShift (transportP w (particleR n e)) (-k-j)) x y z _ _ _ (Real.sqrt (yang (((b:ℤ)+k).toNat) (((c:ℤ)+j).toNat) (((e:ℤ)+(-k-j)).toNat))))
    (transportVolumeLinear (twoFormLower w) (twoFormLower w) (twoFormLower w)
    (transportShift (transportP w (particleR n b)) k) (transportShift (transportP w (particleR n c)) (j+1))
    (transportShift (transportP w (particleR n e)) (-k-(j+1))) x y z _ _ _ (Real.sqrt (yang (((b:ℤ)+k).toNat) (((c:ℤ)+(j+1)).toNat) (((e:ℤ)+(-k-(j+1))).toNat)))) _ _
  rw [eR,eS0,eT,eT0,show ((c:ℤ)+(j+1)).toNat=s+1 by omega,eH,eH0]
  exact hd

end
end YangEvenCuts
