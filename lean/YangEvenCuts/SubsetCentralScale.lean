import YangEvenCuts.SubsetPowerScale
import YangEvenCuts.TransportLayerNumeric
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 600000
variable {n:ℕ}

theorem subsetCentral_flat_diff (n r j:ℕ) (hn:0<n) (hr:r≤n) (hj:j≤n):
    |((j:ℝ)+1)*((n:ℝ)-(j:ℝ))/(n:ℝ)-particleR n r|≤|(j:ℝ)-(r:ℝ)|+1:=by
  have hn0:0<(n:ℝ):=by exact_mod_cast hn
  have hrn:(r:ℝ)≤n:=by exact_mod_cast hr
  have hjn:(j:ℝ)≤n:=by exact_mod_cast hj
  have he:((j:ℝ)+1)*((n:ℝ)-(j:ℝ))/(n:ℝ)-particleR n r=
      ((j:ℝ)-(r:ℝ))*(1-((j:ℝ)+(r:ℝ))/(n:ℝ))+(1-(j:ℝ)/(n:ℝ)):=by
    unfold particleR
    field_simp <;> ring
  have h1:|1-((j:ℝ)+(r:ℝ))/(n:ℝ)|≤1:=by
    apply abs_le.mpr
    constructor <;> (field_simp; linarith [Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) j])
  have h2:|1-(j:ℝ)/(n:ℝ)|≤1:=by
    apply abs_le.mpr
    constructor <;> (field_simp; linarith [Nat.cast_nonneg (α:=ℝ) j])
  rw [he]
  exact (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [mul_le_of_le_one_right (abs_nonneg ((j:ℝ)-(r:ℝ))) h1])

theorem subsetDeviation_point (t:Fin n→ℝ) (i:Fin n):
    |t i-1/(n:ℝ)|≤Real.sqrt (subsetDeviation Finset.univ (1/(n:ℝ)) t):=by
  have H: (t i-1/(n:ℝ))^2≤subsetDeviation Finset.univ (1/(n:ℝ)) t:=by
    unfold subsetDeviation
    exact Finset.single_le_sum (fun k _=>sq_nonneg (t k-1/(n:ℝ))) (Finset.mem_univ i)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt (show 0≤subsetDeviation Finset.univ (1/(n:ℝ)) t from Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  exact H

theorem subsetCentral_flat_positive (t:Fin n→ℝ) (ht:∀ i,0≤t i) (hsum:∑ i,t i=1)
    (hn:4≤n) (j:ℕ) (hj:j≤n)
    (hsmall:2*Real.exp 2*(j:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤1/2):
    subsetFlat n j/2≤subsetElem Finset.univ t j ∧ 0<subsetElem Finset.univ t j:=by
  have h:=subsetElem_relative (Finset.univ:Finset (Fin n)) (by simpa using hn) t (fun i _=>ht i) hsum j (by simpa using hj)
  simp only [Finset.card_univ,Fintype.card_fin] at h
  change _ ∧ 1-subsetElem Finset.univ t j/subsetFlat n j≤_ at h
  have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hf:0<subsetFlat n j:=by
    unfold subsetFlat
    have hh:0<(n.choose j:ℝ):=by exact_mod_cast Nat.choose_pos hj
    positivity
  have H:1/2≤subsetElem Finset.univ t j/subsetFlat n j:=by linarith [h.2]
  have J:subsetFlat n j/2≤subsetElem Finset.univ t j:=by
    have HH:=(le_div_iff₀ hf).mp H
    linarith
  exact ⟨J,lt_of_lt_of_le (by positivity) J⟩

theorem subsetCentral_scale (n r j:ℕ) (hr:0<r) (hrr:r<n) (hj:j<n)
    (d ε:ℝ) (hd:0≤d) (hε:0≤ε)
    (h:|d^2/(((j:ℝ)+1)*((n:ℝ)-(j:ℝ))/(n:ℝ))-1|≤2*ε):
    let R:=particleR n r
    let W:=|(j:ℝ)-(r:ℝ)|+1
    |d/Real.sqrt R-1|≤2*ε*(1+W/R)+W/R:=by
  let R:=particleR n r
  let W:=|(j:ℝ)-(r:ℝ)|+1
  let D:=((j:ℝ)+1)*((n:ℝ)-(j:ℝ))/(n:ℝ)
  have hR:0<R:=(transport_particleR_min hr hrr).1
  have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hjn:(j:ℝ)<n:=by exact_mod_cast hj
  have hD:0<D:=by unfold D; positivity
  have hW:0≤W:=by unfold W; positivity
  have hdiff:|D-R|≤W:=subsetCentral_flat_diff n r j (by omega) hrr.le hj.le
  have hdiff2:|D/R-1|≤W/R:=by
    rw [div_sub_one hR.ne',abs_div,abs_of_pos hR]
    exact div_le_div_of_nonneg_right hdiff hR.le
  have hDr: D/R≤1+W/R:=(by rw [abs_le] at hdiff2; linarith)
  have H:|d^2/R-1|≤2*ε*(1+W/R)+W/R:=by
    rw [show d^2/R-1=(d^2/D-1)*(D/R)+(D/R-1) by field_simp; ring]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul,abs_of_nonneg (div_nonneg hD.le hR.le)]
      exact add_le_add ((mul_le_mul_of_nonneg_right h (div_nonneg hD.le hR.le)).trans (mul_le_mul_of_nonneg_left hDr (by positivity))) hdiff2)
  have hs:0<Real.sqrt R:=Real.sqrt_pos.2 hR
  let a:=d/Real.sqrt R
  have ha:0≤a:=div_nonneg hd hs.le
  have ha2:a^2=d^2/R:=by unfold a; rw [div_pow,Real.sq_sqrt hR.le]
  have habs:|a-1|≤|a^2-1|:=by
    rw [show a^2-1=(a-1)*(a+1) by ring,abs_mul,abs_of_nonneg (by linarith :0≤a+1)]
    nlinarith [mul_nonneg (abs_nonneg (a-1)) ha]
  rw [ha2] at habs
  exact habs.trans H

end YangEvenCuts
