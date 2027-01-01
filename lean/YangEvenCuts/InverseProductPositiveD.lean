import YangEvenCuts.InverseLocalLine
import YangEvenCuts.InverseProductGap
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseProduct_D_pos (a b c:ℝ) (p:Fin n→ℝ) (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1)
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1/10000)
    (hgap:(a/b)/4*(∑ i:Fin n,(p i-b)^2)≤ε/(1-ε)):
    ∀ i:Fin n,1/24 ≤ inverseLocalS (inverseLocalAlpha a b c) (p i)-inverseLocalT (inverseLocalBeta a b c) (p i):=by
  have hb:0<b:=ha.trans_le hab
  have hc:0<c:=hb.trans_le hbc
  let ell:=a/b
  have hel:0<ell:=div_pos ha hb
  have hel1:ell≤1:=(div_le_one hb).2 hab
  have heps:ε/(1-ε)≤1/9999:=by
    apply (div_le_iff₀ (by linarith : 0<1-ε)).2
    linarith
  intro i
  have hm:(p i-b)^2≤∑ k:Fin n,(p k-b)^2:=Finset.single_le_sum (fun k _=>sq_nonneg (p k-b)) (Finset.mem_univ i)
  have he:ell*((p i-b)^2)≤4/9999:=by
    have H:=mul_le_mul_of_nonneg_left hm (show 0≤ell/4 by positivity)
    change ell/4*(∑ k:Fin n,(p k-b)^2)≤_ at hgap
    linarith only [H,hgap,heps]
  have he2:(ell*(p i-b))^2≤(1/48)^2:=by
    have H:=mul_le_mul_of_nonneg_right hel1 (show 0≤ell*(p i-b)^2 by positivity)
    nlinarith only [H,he]
  have habs:|ell*(p i-b)|≤1/48:=by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    exact he2
  obtain ⟨hD,hsl0,hsl⟩:=inverseLocal_D_bounds a b c ha hab hbc hs
  have hh:= (inverseLocal_D a b c (p i) ha hb hc hs).2
  dsimp only at hD hh hsl0 hsl
  have hsmall:2*a/(c*(1+a/b))*(p i-b)≥ -(1/24):=by
    have h1:|2*a/(c*(1+a/b))*(p i-b)|≤1/24:=by
      rw [abs_mul,abs_of_nonneg hsl0]
      have H:=mul_le_mul_of_nonneg_right hsl (abs_nonneg (p i-b))
      have h2:ell*|p i-b|≤1/48:=by rwa [abs_mul,abs_of_pos hel] at habs
      linarith only [H,h2]
    linarith only [(abs_le.mp h1).1]
  linarith only [hh,hsmall,hD]

end YangEvenCuts
