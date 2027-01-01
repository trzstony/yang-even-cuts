import YangEvenCuts.TransportActualCostEdgeSecond
import YangEvenCuts.TransportBilinearError
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

def transportIntClamp (m i:ℤ):ℤ:=max (-m) (min m i)
theorem transportIntClamp_bounds (m:ℤ) (hm:0≤m) (i:ℤ):
    -m≤transportIntClamp m i ∧ transportIntClamp m i≤m:=by
  unfold transportIntClamp
  exact ⟨le_max_left _ _,max_le (by omega) (min_le_left _ _)⟩

theorem transportIntClamp_eq (m i:ℤ) (hi : -m ≤ i) (hi' : i ≤ m):
    transportIntClamp m i=i:=by
  unfold transportIntClamp
  rw [min_eq_right hi',max_eq_right hi]

theorem transportIntClamp_abs (m:ℤ) (hm:0≤m) (i:ℤ):
    |((transportIntClamp m i:ℤ):ℝ)|≤m:=by
  obtain ⟨h₁,h₂⟩:=transportIntClamp_bounds m hm i
  exact abs_le.mpr ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

section
variable {n b c e:ℕ}
noncomputable def transportGrid (w:Form (2*n) 2) (x y z:PlaneFock n) (m₁ m₂ l j:ℤ):TransportSymbolFunctional:=
  let R:=particleR n b
  let S:=particleR n c
  let T:=particleR n e
  let A:=twoFormLower w
  let k:=transportIntClamp m₁ l
  let q:=transportIntClamp m₂ j
  let h:=-k-q
  let r:=((b:ℤ)+k).toNat
  let s:=((c:ℤ)+q).toNat
  let t:=((e:ℤ)+h).toNat
  transportVolumeLinear A A A (transportShift (transportP w R) k) (transportShift (transportP w S) q)
    (transportShift (transportP w T) h) x y z R S T (Real.sqrt (yang r s t))

structure TransportGridWindow (n b c e:ℕ) (m₁ m₂:ℤ) (W₁ W₂ W₃ eps:ℝ):Prop where
  hn:n=b+c+e
  hb:0<b
  hbn:b<n
  hc:0<c
  hcn:c<n
  he:0<e
  hen:e<n
  hm₁:0≤m₁
  hm₂:0≤m₂
  hwb:TransportWindowHyp (particleR n b) W₁ eps
  hwc:TransportWindowHyp (particleR n c) W₂ eps
  hwe:TransportWindowHyp (particleR n e) W₃ eps
  hmW₁:(m₁:ℝ)≤W₁
  hmW₂:(m₂:ℝ)≤W₂
  hmW₃:(m₁:ℝ)+(m₂:ℝ)+1≤W₃

theorem transport_grid_shift_valid (n b:ℕ) (hb:0<b) (hbn:b<n) (W eps:ℝ)
    (hw:TransportWindowHyp (particleR n b) W eps) (l:ℤ) (hl:|(l:ℝ)|≤W):
    1≤(b:ℤ)+l ∧ (b:ℤ)+l<(n:ℤ):=by
  have hR:=transport_particleR_min hb hbn
  dsimp only at hR
  have hW:W+1≤particleR n b:=by linarith [hw.hsmall,hw.hW]
  have hb' : (b:ℝ)+l≥1:=by linarith [hR.2.1,(abs_le.mp hl).1]
  have hn' : (b:ℝ)+l<(n:ℝ):=by linarith [hR.2.2.1,(abs_le.mp hl).2]
  exact ⟨by exact_mod_cast hb',by exact_mod_cast hn'⟩

theorem transport_grid_valid {m₁ m₂:ℤ} {W₁ W₂ W₃ eps:ℝ}
    (H:TransportGridWindow n b c e m₁ m₂ W₁ W₂ W₃ eps) (l j:ℤ):
    let k:=transportIntClamp m₁ l
    let q:=transportIntClamp m₂ j
    let h:=-k-q
    let r:=((b:ℤ)+k).toNat
    let s:=((c:ℤ)+q).toNat
    let t:=((e:ℤ)+h).toNat
    (r:ℤ)=b+k ∧ (s:ℤ)=c+q ∧ (t:ℤ)=e+h ∧ r+s+t=n ∧ 0<r ∧ 0<s ∧ 0<t:=by
  dsimp only
  let k:=transportIntClamp m₁ l
  let q:=transportIntClamp m₂ j
  let h:=-k-q
  have hk:=transportIntClamp_abs m₁ H.hm₁ l
  have hq:=transportIntClamp_abs m₂ H.hm₂ j
  have hh:|(h:ℝ)|≤W₃:=by
    unfold h
    push_cast
    calc
      _≤|(k:ℝ)|+|(q:ℝ)|:=by simpa [abs_neg] using abs_sub (-((k:ℤ):ℝ)) (q:ℝ)
      _≤_:=by linarith [H.hmW₃]
  have hr:=transport_grid_shift_valid n b H.hb H.hbn W₁ eps H.hwb k (hk.trans H.hmW₁)
  have hs:=transport_grid_shift_valid n c H.hc H.hcn W₂ eps H.hwc q (hq.trans H.hmW₂)
  have ht:=transport_grid_shift_valid n e H.he H.hen W₃ eps H.hwe h hh
  have hr':(((b:ℤ)+k).toNat:ℤ)=b+k:=Int.toNat_of_nonneg (by omega)
  have hs':(((c:ℤ)+q).toNat:ℤ)=c+q:=Int.toNat_of_nonneg (by omega)
  have ht':(((e:ℤ)+h).toNat:ℤ)=e+h:=Int.toNat_of_nonneg (by omega)
  have hn:=H.hn
  refine ⟨hr',hs',ht',?_,?_,?_,?_⟩ <;> unfold h at * <;> omega
end
end YangEvenCuts
