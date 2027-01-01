import YangEvenCuts.TransportOneStepActual
import YangEvenCuts.TransportWindowEventual
namespace YangEvenCuts
open scoped InnerProductSpace
set_option maxRecDepth 4096
attribute [local irreducible] transportP transportShift transportExtendedRoot twoFormLower pairCentralProj gradeEmbed in
theorem transport_one_step_eventual :
    ∃ N:ℕ,1≤N ∧ ∀ (r n b:ℕ),N≤r→0<b→b<n→2*(r:ℝ)/3≤particleR n b→
      ∀ (w:Form (2*n) 2), IsUnit w→∀ (l:ℤ),|(l:ℝ)|≤12*transportK r*Real.sqrt (particleR n b)→
      ∀ (x:Form (2*n) (2*b)),
        let R:=particleR n b
        let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
        pairCentralProj (twoFormLower w) R eps (gradeEmbed x)=gradeEmbed x→
        let P:=transportP w R
        let c:=transportLayerFactor n b l
        let D:=transportExtendedRoot w R eps c
        ‖P (transportShift P l (gradeEmbed x))-transportShift P (l+1) (D (gradeEmbed x))‖≤
          2256*transportK r*Real.sqrt eps/Real.sqrt R*‖gradeEmbed x‖:=by
  obtain ⟨N,hN,hh⟩:=transport_window_eventual
  refine ⟨N,hN,?_⟩
  intro r n b hr hb hbn hR w hw l hl x
  dsimp only
  intro hx
  let R:=particleR n b
  let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
  let W:=12*transportK r*Real.sqrt R
  obtain ⟨hW,hsmall,heps,heps1,hδ,hbig⟩:=hh r hr R hR
  have h:=transport_one_step_actual hb hbn w hw W eps hW hsmall heps heps1 hδ hbig l hl x hx
  have hR0:0<R:=(transport_particleR_min hb hbn).1
  have hS:Real.sqrt R≠0:=(Real.sqrt_pos.2 hR0).ne'
  have he:188*W*Real.sqrt eps/R=2256*transportK r*Real.sqrt eps/Real.sqrt R:=by
    unfold W
    field_simp
    rw [Real.sq_sqrt hR0.le]
    ring
  dsimp only at h
  rw [he] at h
  exact h
end YangEvenCuts
