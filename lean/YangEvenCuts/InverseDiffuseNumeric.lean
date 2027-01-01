import YangEvenCuts.InverseProductZBounds
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseTopProbability_total (z:Fin n→ℝ) (hz:∀ i,(z i)^2≤1728):
    let T:=∑ i,(z i)^2
    let μ:=∑ i,inverseTopProbability (z i)
    μ≤T ∧ T≤1729*μ:=by
  have h (i:Fin n):inverseTopProbability (z i)≤(z i)^2 ∧ (z i)^2≤1729*inverseTopProbability (z i):=by
    unfold inverseTopProbability
    constructor
    · apply (div_le_iff₀ (by positivity)).2
      nlinarith only [sq_nonneg ((z i)^2)]
    · rw [←mul_div_assoc]
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [mul_nonneg (sq_nonneg (z i)) (show 0≤1728-(z i)^2 by linarith [hz i])]
  refine ⟨Finset.sum_le_sum (fun i _=>(h i).1),?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>(h i).2)

theorem inverse_deviation_mean (v:Fin n→ℝ) (hn:0<n) (d:ℝ):
    let μ:=(∑ i,v i)/(n:ℝ)
    (∑ i:Fin n,(v i-μ)^2)≤∑ i:Fin n,(v i-d)^2:=by
  let μ:=(∑ i:Fin n,v i)/(n:ℝ)
  have hn0:0<(n:ℝ):=by exact_mod_cast hn
  have hsum:∑ i:Fin n,(v i-μ)=0:=by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change _-(n:ℝ)*μ=0
    unfold μ
    field_simp <;> ring
  have he:(∑ i:Fin n,(v i-d)^2)=(∑ i:Fin n,(v i-μ)^2)+(n:ℝ)*(μ-d)^2:=by
    have h (i:Fin n):(v i-d)^2=(v i-μ)^2+2*(μ-d)*(v i-μ)+(μ-d)^2:=by ring
    simp_rw [h]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hsum,mul_zero,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (∑ i:Fin n,(v i-μ)^2)≤_
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem inverse_diffuse_numeric (r s:ℝ) (hr:1≤r) (hrs:r≤s) (hn:0<n)
    (p v:Fin n→ℝ) (b d E:ℝ) (hE:0≤E) (hT:r/4≤∑ i:Fin n,v i)
    (hdev:∀ i,|v i-d|≤500000000*(r/s)*|p i-b|)
    (hgap:(r/s)/4*(∑ i:Fin n,(p i-b)^2)≤E):
    r*s*(∑ i:Fin n,(v i/(∑ j:Fin n,v j)-1/(n:ℝ))^2)≤64*500000000^2*E:=by
  let T:=∑ i:Fin n,v i
  let ell:=r/s
  let C:ℝ:=500000000
  have hr0:0<r:=by linarith
  have hs0:0<s:=hr0.trans_le hrs
  have hT0:0<T:=by linarith
  have hn0:0<(n:ℝ):=by exact_mod_cast hn
  have hell0:0≤ell:=div_nonneg hr0.le hs0.le
  have hlow:(r/4)^2≤T^2:=pow_le_pow_left₀ (by positivity) hT 2
  have h1:(∑ i:Fin n,(v i/T-1/(n:ℝ))^2)=
      (∑ i:Fin n,(v i-T/(n:ℝ))^2)/T^2:=by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←div_pow]
    congr 1
    field_simp <;> ring
    <;> ring
  have h2:(∑ i:Fin n,(v i-T/(n:ℝ))^2)≤∑ i:Fin n,(v i-d)^2:=inverse_deviation_mean v hn d
  have h3:(∑ i:Fin n,(v i-d)^2)≤C^2*ell^2*(∑ i:Fin n,(p i-b)^2):=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have H:=pow_le_pow_left₀ (abs_nonneg (v i-d)) (hdev i) 2
    rw [sq_abs,mul_pow,mul_pow,sq_abs] at H
    exact H
  change r*s*(∑ i:Fin n,(v i/T-1/(n:ℝ))^2)≤_
  rw [h1]
  apply (le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h2.trans h3) (sq_nonneg T)) (by positivity)))
  have h4:C^2*ell^2*(∑ i:Fin n,(p i-b)^2)/T^2≤
      C^2*ell^2*(∑ i:Fin n,(p i-b)^2)/(r/4)^2:=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
  apply (le_trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
  have h5:r*s*(C^2*ell^2*(∑ i:Fin n,(p i-b)^2)/(r/4)^2)=16*C^2*ell*(∑ i:Fin n,(p i-b)^2):=by
    unfold ell
    field_simp <;> ring
    <;> ring
  rw [h5]
  have h6:=mul_le_mul_of_nonneg_left hgap (show 0≤64*C^2 by positivity)
  -- this last calculation is a scalar factor rearrangement
  dsimp [C,ell] at h6 ⊢
  nlinarith only [h6]

end YangEvenCuts
