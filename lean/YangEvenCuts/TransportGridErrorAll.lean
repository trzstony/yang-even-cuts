import YangEvenCuts.TransportGridTail
namespace YangEvenCuts
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 500000
noncomputable def transportMinL (eps a:ℝ):ℝ:=transportDerivativeCost*min eps a⁻¹
noncomputable def transportBaseErr (ρ W₁ W₃ R T eps L:ℝ):ℝ:=
  ρ*(752*W₁*Real.sqrt eps/R+752*W₃*Real.sqrt eps/T)*(1+L)+
    2*ρ*L^2*Real.exp transportDerivativeCost

theorem transportMinL_nonneg (eps a:ℝ) (he:0<eps) (ha:0<a):0≤transportMinL eps a:=
  mul_nonneg transportDerivativeCost_pos.le (le_min he.le (inv_nonneg.mpr ha.le))

theorem transportBaseErr_nonneg (ρ W₁ W₃ R T eps L:ℝ) (hρ:0≤ρ) (h₁:0≤W₁) (h₃:0≤W₃)
    (hR:0≤R) (hT:0≤T) (hL:0≤L):0≤transportBaseErr ρ W₁ W₃ R T eps L:=by
  unfold transportBaseErr
  positivity

theorem transport_floor_interior (X:ℝ) (hn:∀ l:ℤ,X≠(l:ℝ)):
    (⌊X⌋:ℝ)<X ∧ X<(⌊X⌋:ℝ)+1:=
  ⟨lt_of_le_of_ne (Int.floor_le X) (Ne.symm (hn _)),Int.lt_floor_add_one X⟩

section
variable {n b c e:ℕ} {m₁ m₂:ℤ} {W₁ W₂ W₃ eps ρmax:ℝ}
attribute [local irreducible] transportGridError
theorem transportGrid_error_all_first (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρmax)
    (a d ρ X Y:ℝ) (he:0<eps) (ha:0<a) (hd:0<d) (hρ:|ρ|≤1/2)
    (i j:ℕ) (hij:i+j≤1) (hn:∀ l:ℤ,X≠(l:ℝ)):
    let L₁:=transportMinL eps a
    let L₂:=transportMinL eps d
    let M:=transportGaussianCost^2*L₁^i*L₂^j
    let B:=transportBaseErr ρmax W₁ W₃ (particleR n b) (particleR n e) eps L₁
    ‖transportGridError w x y z b c e m₁ m₂ (fun p=>(p.1:ℂ)) (transportGaussianWeighted a d ρ i j) X Y false‖≤
      M*(B+ρmax*L₁*(if (m₁:ℝ)≤|X| then 1 else 0)):=by
  dsimp only
  let L₁:=transportMinL eps a
  let L₂:=transportMinL eps d
  let M:=transportGaussianCost^2*L₁^i*L₂^j
  let B:=transportBaseErr ρmax W₁ W₃ (particleR n b) (particleR n e) eps L₁
  have hL₁:=transportMinL_nonneg eps a he ha
  have hL₂:=transportMinL_nonneg eps d he hd
  have hM:0≤M:=by unfold M; positivity
  have hB:0≤B:=transportBaseErr_nonneg _ _ _ _ _ _ _ H.hρ
    (by linarith [H.window.hwb.hW]) (by linarith [H.window.hwe.hW])
    (transport_particleR_min H.window.hb H.window.hbn).1.le
    (transport_particleR_min H.window.he H.window.hen).1.le hL₁
  by_cases hi:-(m₁:ℝ)<X ∧ X<(m₁:ℝ)
  · obtain ⟨hf,hf'⟩:=transport_floor_interior X hn
    have h:=transportGrid_gaussian_first w x y z H a d ρ X Y he ha hd hρ i j hij ⌊X⌋ hi.1 hi.2 hf hf'
    change ‖_‖≤ρmax*(752*W₁*Real.sqrt eps/particleR n b+752*W₃*Real.sqrt eps/particleR n e)*M*(1+L₁)+
      2*ρmax*(M*L₁^2)*Real.exp transportDerivativeCost at h
    have htail:¬(m₁:ℝ)≤|X|:=not_le.mpr (abs_lt.mpr hi)
    rw [if_neg htail,mul_zero,add_zero]
    exact h.trans_eq (by dsimp [M,L₁,L₂,transportBaseErr]; ring)
  · have ho:X< -(m₁:ℝ) ∨ (m₁:ℝ)<X:=by
      have h₁:X≠-(m₁:ℝ):=by simpa only [Int.cast_neg] using hn (-m₁)
      have h₂:=hn m₁
      push_neg at hi
      by_cases hh: X< -(m₁:ℝ)
      · exact Or.inl hh
      · exact Or.inr (lt_of_le_of_ne (hi (lt_of_le_of_ne (le_of_not_gt hh) h₁.symm)) h₂.symm)
    have htail:(m₁:ℝ)≤|X|:=by rcases ho with h|h; exact le_of_lt (lt_abs.mpr (Or.inr (by linarith))); exact le_of_lt (lt_abs.mpr (Or.inl h))
    have h:=transportGrid_clamped_first w x y z H a d ρ X Y he ha hd hρ i j hij ho
    change ‖_‖≤ρmax*(M*L₁) at h
    rw [if_pos htail,mul_one]
    apply h.trans
    calc
      _=M*(ρmax*L₁):=by ring
      _≤M*(B+ρmax*L₁):=mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB) hM

theorem transportGrid_error_all_second (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρmax)
    (a d ρ X Y:ℝ) (he:0<eps) (ha:0<a) (hd:0<d) (hρ:|ρ|≤1/2)
    (i j:ℕ) (hij:i+j≤1) (hn:∀ l:ℤ,Y≠(l:ℝ)):
    let L₁:=transportMinL eps a
    let L₂:=transportMinL eps d
    let M:=transportGaussianCost^2*L₁^i*L₂^j
    let B:=transportBaseErr ρmax W₂ W₃ (particleR n c) (particleR n e) eps L₂
    ‖transportGridError w x y z b c e m₁ m₂ (fun p=>(p.2:ℂ)) (transportGaussianWeighted a d ρ i j) X Y true‖≤
      M*(B+ρmax*L₂*(if (m₂:ℝ)≤|Y| then 1 else 0)):=by
  dsimp only
  let L₁:=transportMinL eps a
  let L₂:=transportMinL eps d
  let M:=transportGaussianCost^2*L₁^i*L₂^j
  let B:=transportBaseErr ρmax W₂ W₃ (particleR n c) (particleR n e) eps L₂
  have hL₁:=transportMinL_nonneg eps a he ha
  have hL₂:=transportMinL_nonneg eps d he hd
  have hM:0≤M:=by unfold M; positivity
  have hB:0≤B:=transportBaseErr_nonneg _ _ _ _ _ _ _ H.hρ
    (by linarith [H.window.hwc.hW]) (by linarith [H.window.hwe.hW])
    (transport_particleR_min H.window.hc H.window.hcn).1.le
    (transport_particleR_min H.window.he H.window.hen).1.le hL₂
  by_cases hi:-(m₂:ℝ)<Y ∧ Y<(m₂:ℝ)
  · obtain ⟨hf,hf'⟩:=transport_floor_interior Y hn
    have h:=transportGrid_gaussian_second w x y z H a d ρ X Y he ha hd hρ i j hij ⌊Y⌋ hi.1 hi.2 hf hf'
    change ‖_‖≤ρmax*(752*W₂*Real.sqrt eps/particleR n c+752*W₃*Real.sqrt eps/particleR n e)*M*(1+L₂)+
      2*ρmax*(M*L₂^2)*Real.exp transportDerivativeCost at h
    have htail:¬(m₂:ℝ)≤|Y|:=not_le.mpr (abs_lt.mpr hi)
    rw [if_neg htail,mul_zero,add_zero]
    exact h.trans_eq (by dsimp [M,L₁,L₂,transportBaseErr]; ring)
  · have ho:Y< -(m₂:ℝ) ∨ (m₂:ℝ)<Y:=by
      have h₁:Y≠-(m₂:ℝ):=by simpa only [Int.cast_neg] using hn (-m₂)
      have h₂:=hn m₂
      push_neg at hi
      by_cases hh: Y< -(m₂:ℝ)
      · exact Or.inl hh
      · exact Or.inr (lt_of_le_of_ne (hi (lt_of_le_of_ne (le_of_not_gt hh) h₁.symm)) h₂.symm)
    have htail:(m₂:ℝ)≤|Y|:=by rcases ho with h|h; exact le_of_lt (lt_abs.mpr (Or.inr (by linarith))); exact le_of_lt (lt_abs.mpr (Or.inl h))
    have h:=transportGrid_clamped_second w x y z H a d ρ X Y he ha hd hρ i j hij ho
    change ‖_‖≤ρmax*(M*L₂) at h
    rw [if_pos htail,mul_one]
    apply h.trans
    calc
      _=M*(ρmax*L₂):=by ring
      _≤M*(B+ρmax*L₂):=mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB) hM
end
end YangEvenCuts
