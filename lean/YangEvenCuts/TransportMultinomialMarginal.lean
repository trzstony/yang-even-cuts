import YangEvenCuts.PrimitiveBinomial
import YangEvenCuts.TransportMultinomialLog
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 600000

theorem transport_choose_factorial_real (n h:ℕ) (hh:h≤n):
    (n.choose h:ℝ)*(h.factorial:ℝ)*((n-h).factorial:ℝ)=(n.factorial:ℝ):=by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hh

theorem transportMultinomialMass_split (r s t h i j:ℕ) (hr:0<r) (hs:0 < s) (ht:0 < t)
    (hn:r+s+t=h+i+j):
    let n:=r+s+t
    transportMultinomialMass r s t h i j=
      primitiveBinomialMass n ((r:ℝ)/n) h * primitiveBinomialMass (n-h) ((s:ℝ)/(s+t:ℕ)) i:=by
  dsimp only
  let n:=r+s+t
  have hhn:h≤n:=by unfold n; omega
  have hin:i≤n-h:=by unfold n; omega
  have hsub:n-h=i+j:=by unfold n; omega
  have hj:n-h-i=j:=by omega
  have h₁:=transport_choose_factorial_real n h hhn
  have h₂:=transport_choose_factorial_real (n-h) i hin
  rw [hj] at h₂
  have hcoef:((n.factorial:ℝ)/(h.factorial*i.factorial*j.factorial:ℝ))=
      (n.choose h:ℝ)*((n-h).choose i:ℝ):=by
    push_cast
    apply (div_eq_iff (by positivity : (h.factorial:ℝ)*(i.factorial:ℝ)*(j.factorial:ℝ)≠0)).2
    calc
      _=(n.choose h:ℝ)*(h.factorial:ℝ)*((n-h).factorial:ℝ):=h₁.symm
      _=_:=by rw [←h₂]; ring
  have hn0:0<(n:ℝ):=by unfold n; positivity
  have hst0:0<((s+t:ℕ):ℝ):=by positivity
  have ha:1-(r:ℝ)/n=((s+t:ℕ):ℝ)/n:=by unfold n; push_cast; field_simp; ring
  have hb:1-(s:ℝ)/(s+t:ℕ)=(t:ℝ)/(s+t:ℕ):=by push_cast; field_simp; ring
  unfold transportMultinomialMass primitiveBinomialMass
  dsimp only
  change ((n.factorial:ℝ)/(h.factorial*i.factorial*j.factorial:ℝ))*((r:ℝ)/n)^h*((s:ℝ)/n)^i*((t:ℝ)/n)^j=
    ((n.choose h:ℝ)*((r:ℝ)/n)^h*(1-(r:ℝ)/n)^(n-h))*
      (((n-h).choose i:ℝ)*((s:ℝ)/(s+t:ℕ))^i*(1-(s:ℝ)/(s+t:ℕ))^(n-h-i))
  rw [hcoef,ha,hb,hj]
  rw [show ((↑(s+t:ℕ):ℝ)/n)^(n-h)=
    (((s+t:ℕ):ℝ)/n)^i*(((s+t:ℕ):ℝ)/n)^j by rw [hsub,pow_add]]
  have hsE:(((s+t:ℕ):ℝ)/n)^i*((s:ℝ)/(s+t:ℕ))^i=((s:ℝ)/n)^i:=by
    rw [←mul_pow]
    congr 1
    field_simp
  have htE:(((s+t:ℕ):ℝ)/n)^j*((t:ℝ)/(s+t:ℕ))^j=((t:ℝ)/n)^j:=by
    rw [←mul_pow]
    congr 1
    field_simp
  rw [show ((n.choose h:ℝ)*((r:ℝ)/n)^h*
      ((((s+t:ℕ):ℝ)/n)^i*(((s+t:ℕ):ℝ)/n)^j))*
      (((n-h).choose i:ℝ)*((s:ℝ)/(s+t:ℕ))^i*((t:ℝ)/(s+t:ℕ))^j)=
    (n.choose h:ℝ)*((n-h).choose i:ℝ)*((r:ℝ)/n)^h*
      ((((s+t:ℕ):ℝ)/n)^i*((s:ℝ)/(s+t:ℕ))^i)*
      ((((s+t:ℕ):ℝ)/n)^j*((t:ℝ)/(s+t:ℕ))^j) by ring,
    hsE,htE]

theorem transport_multinomial_first_marginal (r s t h:ℕ) (hr:0<r) (hs:0 < s) (ht:0 < t) (hh:h≤r+s+t):
    let n:=r+s+t
    (∑ i∈Finset.range (n-h+1),transportMultinomialMass r s t h i (n-h-i))=
      primitiveBinomialMass n ((r:ℝ)/n) h:=by
  dsimp only
  let n:=r+s+t
  have he (i:ℕ) (hi:i∈Finset.range (n-h+1)):
      transportMultinomialMass r s t h i (n-h-i)=primitiveBinomialMass n ((r:ℝ)/n) h*
        primitiveBinomialMass (n-h) ((s:ℝ)/(s+t:ℕ)) i:=by
    have hi':i≤n-h:=by have :=Finset.mem_range.mp hi; omega
    exact transportMultinomialMass_split r s t h i (n-h-i) hr hs ht (by unfold n at *; omega)
  rw [Finset.sum_congr rfl he,←Finset.mul_sum,primitiveBinomial_sum,mul_one]

theorem transport_multinomial_swap (r s t h i j:ℕ):
    transportMultinomialMass r s t h i j=transportMultinomialMass s r t i h j:=by
  unfold transportMultinomialMass
  dsimp only
  rw [show r+s+t=s+r+t by omega]
  push_cast
  ring

theorem transport_multinomial_total (r s t:ℕ) (hr:0<r) (hs:0 < s) (ht:0 < t):
    let n:=r+s+t
    ∑ h∈Finset.range (n+1),∑ i∈Finset.range (n-h+1),transportMultinomialMass r s t h i (n-h-i)=1:=by
  dsimp only
  rw [Finset.sum_congr rfl (fun h hh=>transport_multinomial_first_marginal r s t h hr hs ht
    (by have :=Finset.mem_range.mp hh; omega)),primitiveBinomial_sum]
end YangEvenCuts
