import YangEvenCuts.TransportSortedNeighbor
namespace YangEvenCuts
set_option maxHeartbeats 400000

def transportAnchored (j q x:ℕ):Prop:=|(x:ℝ)-q|≤(j:ℝ)/22000*q

theorem transport_anchor_zero (q:ℕ):transportAnchored 0 q q:=by simp [transportAnchored]

theorem transport_anchor_coarse (j q x:ℕ) (hj:j≤1100) (h:transportAnchored j q x):
    (9/10:ℝ)*q≤(x:ℝ) ∧ (x:ℝ)≤(11/10:ℝ)*q:=by
  have hj':(j:ℝ)≤1100:=by exact_mod_cast hj
  have hs:(j:ℝ)/22000*q≤(1/10:ℝ)*q:=by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg q)
    linarith
  obtain ⟨h₁,h₂⟩:=abs_le.mp (h.trans hs)
  constructor <;> linarith only [h₁,h₂]

theorem transport_anchor_step (j q x y:ℕ) (hj:j≤1100) (h:transportAnchored j q x)
    (h₁:(1-1/44000:ℝ)*x≤(y:ℝ)) (h₂:(y:ℝ)≤(1+1/44000:ℝ)*x):
    transportAnchored (j+1) q y:=by
  have hc:=transport_anchor_coarse j q x hj h
  have hxy:|(y:ℝ)-x|≤(1/44000:ℝ)*x:=abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩
  unfold transportAnchored at h ⊢
  calc
    _=|((y:ℝ)-x)+((x:ℝ)-q)|:=by congr 1; ring
    _≤|(y:ℝ)-x|+|(x:ℝ)-q|:=abs_add_le _ _
    _≤(1/44000:ℝ)*x+(j:ℝ)/22000*q:=add_le_add hxy h
    _≤_:=by push_cast; nlinarith only [hc.2,show 0≤(q:ℝ) by positivity]

theorem transport_anchor_quadratic (C:ℝ) (hC:0<C) (j r s a b:ℕ) (hj:j≤1100)
    (hrs:(s:ℝ)≤C*(r:ℝ)^2) (ha:transportAnchored j r a) (hb:transportAnchored j s b):
    (b:ℝ)≤2*C*(a:ℝ)^2:=by
  obtain ⟨ha₁,ha₂⟩:=transport_anchor_coarse j r a hj ha
  obtain ⟨hb₁,hb₂⟩:=transport_anchor_coarse j s b hj hb
  have hh:=pow_le_pow_left₀ (by positivity : 0≤(9/10:ℝ)*r) ha₁ 2
  have hh':(81/100:ℝ)*(r:ℝ)^2≤(a:ℝ)^2:=by nlinarith only [hh]
  calc
    _≤(11/10:ℝ)*s:=hb₂
    _≤(11/10:ℝ)*(C*(r:ℝ)^2):=mul_le_mul_of_nonneg_left hrs (by norm_num)
    _≤2*C*(a:ℝ)^2:=by
      nlinarith only [mul_le_mul_of_nonneg_left hh' hC.le,show 0≤C*(r:ℝ)^2 by positivity]

end YangEvenCuts
