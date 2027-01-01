import YangEvenCuts.SubsetCentralScale
import YangEvenCuts.SubsetBinomialWindow
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 600000

theorem subsetCentral_indices (n r j:ℕ) (hr:100≤r) (hn:3*r≤n)
    (hj:|(j:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+3):
    1≤j ∧ j<n ∧ j+1≤2*r ∧ 3*j≤2*n:=by
  have hr0:0≤(r:ℝ):=Nat.cast_nonneg _
  have hr100:100≤(r:ℝ):=by exact_mod_cast hr
  have hn':3*(r:ℝ)≤n:=by exact_mod_cast hn
  have hsq:=Real.sq_sqrt hr0
  have hnon:=Real.sqrt_nonneg (r:ℝ)
  have hs:10≤Real.sqrt (r:ℝ):=by
    apply le_of_sq_le_sq _ hnon
    nlinarith only [hr100,hsq]
  have hs2:2*Real.sqrt (r:ℝ)+4≤(r:ℝ)/2:=by
    nlinarith only [hsq,hs,mul_nonneg (show 0≤Real.sqrt (r:ℝ)-10 by linarith) (show 0≤Real.sqrt (r:ℝ)+6 by linarith)]
  rw [abs_le] at hj
  have h1:1≤(j:ℝ):=by linarith
  have h2:(j:ℝ)<n:=by linarith
  have h3:(j:ℝ)+1≤2*(r:ℝ):=by linarith
  have h4:3*(j:ℝ)≤2*(n:ℝ):=by linarith
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3,by exact_mod_cast h4⟩

theorem subsetCentral_R (n r:ℕ) (hr:0<r) (hn:3*r≤n):
    (2/3:ℝ)*(r:ℝ)≤particleR n r ∧ particleR n r≤r:=by
  have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hrn:3*(r:ℝ)≤n:=by exact_mod_cast hn
  have hbr:(r:ℝ)/(n:ℝ)≤1/3:=(div_le_iff₀ hn0).2 (by linarith)
  refine ⟨?_,(transport_particleR_min hr (by omega:r<n)).2.1⟩
  unfold particleR
  nlinarith only [mul_le_mul_of_nonneg_right hbr (Nat.cast_nonneg (α:=ℝ) r)]

theorem subsetCentralWindow_support (n r:ℕ) (hr:0<r) (hn:3*r≤n) (K:ℝ) (hK:1≤K):
    subsetCentralWindow n r⊆transportYSupport n r K:=by
  intro j hj
  have hR:0<particleR n r:=(transport_particleR_min hr (by omega:r<n)).1
  have hR2: (2/3:ℝ)*(r:ℝ)≤particleR n r:=(subsetCentral_R n r hr hn).1
  have h1:2*Real.sqrt (r:ℝ)≤3*Real.sqrt (particleR n r):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hR.le]
    nlinarith only [hR2]
  have h2:2*Real.sqrt (r:ℝ)≤3*K*Real.sqrt (particleR n r):=h1.trans (by nlinarith only [mul_le_mul_of_nonneg_right hK (show 0≤3*Real.sqrt (particleR n r) by positivity)])
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,((Finset.mem_filter.mp hj).2).trans h2⟩

end YangEvenCuts
