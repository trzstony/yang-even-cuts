import YangEvenCuts.TransportMultiTail
import YangEvenCuts.TransportRoundedLocal
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 450000
section
variable {ι:Type*} [DecidableEq ι]
theorem transport_distribution_matching (P Q G:Finset ι) (hGP:G⊆P) (hGQ:G⊆Q)
    (p q g:ι→ℝ) (F Z:ι→ℂ) (ρ δ ε₁ ε₂:ℝ)
    (hρ:0≤ρ) (hδ:0≤δ) (hδ1:δ≤1/2)
    (hp:∀ i∈P,0≤p i) (hq:∀ i∈Q,0≤q i) (hg:∀ i∈G,0≤g i)
    (hqsum:∑ i∈Q,q i≤1)
    (hP:∑ i∈P\G,p i≤ε₁) (hQ:∑ i∈Q\G,q i≤ε₂)
    (hF:∀ i∈P,‖F i‖≤ρ) (hZ:∀ i∈Q,‖Z i‖≤ρ) (he:∀ i∈G,F i=Z i)
    (hpG:∀ i∈G,|p i-g i|≤δ*g i) (hqG:∀ i∈G,|q i-g i|≤δ*g i):
    ‖(∑ i∈P,(p i:ℂ)*F i)-(∑ i∈Q,(q i:ℂ)*Z i)‖≤ρ*(ε₁+ε₂+4*δ):=by
  have hqG₀:∑ i∈G,q i≤1:=(Finset.sum_le_sum_of_subset_of_nonneg hGQ (fun i hi _=>hq i hi)).trans hqsum
  have hgq (i:ι) (hi:i∈G):g i≤2*q i:=by
    have hlow: -(δ*g i)≤q i-g i:=(abs_le.mp (hqG i hi)).1
    have hh:=mul_le_mul_of_nonneg_right hδ1 (hg i hi)
    linarith
  have hgs:∑ i∈G,g i≤2:=by
    calc
      _≤∑ i∈G,2*q i:=Finset.sum_le_sum hgq
      _=2*(∑ i∈G,q i):=by rw [Finset.mul_sum]
      _≤2:=by linarith
  have hgood (i:ι) (hi:i∈G):‖(p i:ℂ)*F i-(q i:ℂ)*Z i‖≤2*δ*g i*ρ:=by
    rw [←he i hi,←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hdiff:|p i-q i|≤2*δ*g i:=by
      calc
        _=|p i-g i+(g i-q i)|:=by ring_nf
        _≤|p i-g i|+|g i-q i|:=abs_add_le _ _
        _≤δ*g i+δ*g i:=by rw [abs_sub_comm (g i)]; exact add_le_add (hpG i hi) (hqG i hi)
        _=_:=by ring
    exact mul_le_mul hdiff (hF i (hGP hi)) (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hδ) (hg i hi))
  have hGsum:‖(∑ i∈G,(p i:ℂ)*F i)-(∑ i∈G,(q i:ℂ)*Z i)‖≤4*δ*ρ:=by
    rw [←Finset.sum_sub_distrib]
    calc
      _≤∑ i∈G,‖(p i:ℂ)*F i-(q i:ℂ)*Z i‖:=norm_sum_le _ _
      _≤∑ i∈G,2*δ*g i*ρ:=Finset.sum_le_sum hgood
      _=(2*δ*ρ)*(∑ i∈G,g i):=by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _≤4*δ*ρ:=by nlinarith [mul_le_mul_of_nonneg_left hgs (show 0≤2*δ*ρ by positivity)]
  have hPsum:‖∑ i∈P\G,(p i:ℂ)*F i‖≤ρ*ε₁:=by
    calc
      _≤∑ i∈P\G,‖(p i:ℂ)*F i‖:=norm_sum_le _ _
      _≤∑ i∈P\G,ρ*p i:=by
        apply Finset.sum_le_sum
        intro i hi
        have h:=Finset.mem_sdiff.mp hi
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i h.1),mul_comm ρ]
        exact mul_le_mul_of_nonneg_left (hF i h.1) (hp i h.1)
      _=ρ*(∑ i∈P\G,p i):=by rw [Finset.mul_sum]
      _≤_:=mul_le_mul_of_nonneg_left hP hρ
  have hQsum:‖∑ i∈Q\G,(q i:ℂ)*Z i‖≤ρ*ε₂:=by
    calc
      _≤∑ i∈Q\G,‖(q i:ℂ)*Z i‖:=norm_sum_le _ _
      _≤∑ i∈Q\G,ρ*q i:=by
        apply Finset.sum_le_sum
        intro i hi
        have h:=Finset.mem_sdiff.mp hi
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hq i h.1),mul_comm ρ]
        exact mul_le_mul_of_nonneg_left (hZ i h.1) (hq i h.1)
      _=ρ*(∑ i∈Q\G,q i):=by rw [Finset.mul_sum]
      _≤_:=mul_le_mul_of_nonneg_left hQ hρ
  rw [←Finset.sum_sdiff hGP,←Finset.sum_sdiff hGQ]
  rw [show ((∑ i∈P\G,(p i:ℂ)*F i)+(∑ i∈G,(p i:ℂ)*F i))-
    ((∑ i∈Q\G,(q i:ℂ)*Z i)+(∑ i∈G,(q i:ℂ)*Z i))=
    ((∑ i∈G,(p i:ℂ)*F i)-(∑ i∈G,(q i:ℂ)*Z i))+((∑ i∈P\G,(p i:ℂ)*F i)-(∑ i∈Q\G,(q i:ℂ)*Z i)) by ring]
  exact (norm_add_le _ _).trans ((add_le_add hGsum ((norm_sub_le _ _).trans (add_le_add hPsum hQsum))).trans_eq (by ring))
end
end YangEvenCuts
