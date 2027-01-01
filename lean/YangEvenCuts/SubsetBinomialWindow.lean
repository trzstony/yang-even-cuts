import YangEvenCuts.SubsetGradeProjection
import YangEvenCuts.InverseBernoulli
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 650000

theorem subsetBinom_expectation (n:ℕ) (a:ℝ) (ha:0≤a) (ha1:a≤1) (F:ℕ→ℝ):
    ∑ j∈Finset.range (n+1),(transportBinomWeight n j a)^2*F j=
      ∑ I:Finset (Fin n),inverseBernoulliMass (fun _=>a) I*F I.card:=by
  classical
  rw [←Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.range (n+1)) (g:=fun I:Finset (Fin n)=>I.card) (fun I _=>Finset.mem_range.mpr (by have H:=Finset.card_le_univ I; simp at H; omega))]
  apply Finset.sum_congr rfl
  intro j hj
  have hset:Finset.univ.filter (fun I:Finset (Fin n)=>I.card=j)=(Finset.univ:Finset (Fin n)).powersetCard j:=by
    ext I
    simp [Finset.mem_powersetCard]
  rw [hset]
  have hval (I:Finset (Fin n)) (hi:I∈(Finset.univ:Finset (Fin n)).powersetCard j):
      inverseBernoulliMass (fun _=>a) I*F I.card=a^j*(1-a)^(n-j)*F j:=by
    unfold inverseBernoulliMass
    simp only [Finset.prod_const,Finset.card_compl,Fintype.card_fin,(Finset.mem_powersetCard.mp hi).2]
  calc
    _=(n.choose j:ℝ)*(a^j*(1-a)^(n-j)*F j):=by
      unfold transportBinomWeight
      rw [Real.sq_sqrt (by positivity)]
      ring
    _=∑ I∈(Finset.univ:Finset (Fin n)).powersetCard j,a^j*(1-a)^(n-j)*F j:=by
      rw [Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _=_:=Finset.sum_congr rfl (fun I hi=>(hval I hi).symm)

theorem subsetBinom_variance (n r:ℕ) (hn:0<n) (hr:r≤n):
    ∑ j∈Finset.range (n+1),(transportBinomWeight n j ((r:ℝ)/n))^2*((j:ℝ)-(r:ℝ))^2=
      particleR n r:=by
  let a:ℝ:=(r:ℝ)/n
  have ha:0≤a:=by positivity
  have ha1:a≤1:=(div_le_one (by positivity :0<(n:ℝ))).mpr (by exact_mod_cast hr)
  have H:=inverseBernoulli_variance (n:=n) (fun _=>a)
  have hmean:(∑ _i:Fin n,a)=(r:ℝ):=by
    simp [a]
    field_simp
  have hvar:(∑ _i:Fin n,a*(1-a))=particleR n r:=by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold a particleR
    field_simp
  change (∑ I:Finset (Fin n),inverseBernoulliMass (fun _=>a) I*((I.card:ℝ)-(∑ _i:Fin n,a))^2)=∑ _i:Fin n,a*(1-a) at H
  rw [hmean,hvar] at H
  rw [subsetBinom_expectation n a ha ha1 (fun j=>((j:ℝ)-(r:ℝ))^2)]
  exact H

noncomputable def subsetCentralWindow (n r:ℕ):Finset ℕ:=
    (Finset.range (n+1)).filter (fun j=>|(j:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ))

theorem subsetBinom_window_mass (n r:ℕ) (hr:0<r) (hrn:r<n):
    3/4≤∑ j∈subsetCentralWindow n r,(transportBinomWeight n j ((r:ℝ)/n))^2:=by
  let a:ℝ:=(r:ℝ)/n
  let f:=fun j=>(transportBinomWeight n j a)^2
  let good:=subsetCentralWindow n r
  let bad:=(Finset.range (n+1))\good
  have hr0:0<(r:ℝ):=by exact_mod_cast hr
  have ha:0≤a:=by positivity
  have ha1:a≤1:=(div_le_one (by exact_mod_cast (show 0<n by omega) :0<(n:ℝ))).mpr (by exact_mod_cast hrn.le)
  have H:=subsetBinom_variance n r (by omega) hrn.le
  have hR:particleR n r≤r:=(transport_particleR_min hr hrn).2.1
  have hs:good⊆Finset.range (n+1):=Finset.filter_subset _ _
  have Hmass:=Finset.sum_sdiff (f:=f) hs
  change (∑ j∈bad,f j)+(∑ j∈good,f j)=∑ j∈Finset.range (n+1),f j at Hmass
  rw [show (∑ j∈Finset.range (n+1),f j)=1 from transport_binomial_squares n a ha ha1] at Hmass
  have HB:4*(r:ℝ)*(∑ j∈bad,f j)≤particleR n r:=by
    calc
      _≤∑ j∈bad,f j*((j:ℝ)-(r:ℝ))^2:=by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        have hb:=Finset.mem_sdiff.mp hj
        have hh:¬|(j:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ):=fun h=>hb.2 (Finset.mem_filter.mpr ⟨hb.1,h⟩)
        have hsq:=pow_le_pow_left₀ (show 0≤2*Real.sqrt (r:ℝ) by positivity) (le_of_lt (lt_of_not_ge hh)) 2
        rw [mul_pow,Real.sq_sqrt hr0.le,sq_abs] at hsq
        have h':4*(r:ℝ)≤((j:ℝ)-(r:ℝ))^2:=by nlinarith only [hsq]
        nlinarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg (transportBinomWeight n j a))]
      _≤∑ j∈Finset.range (n+1),f j*((j:ℝ)-(r:ℝ))^2:=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) (fun j _ _=>by unfold f; positivity)
      _=_:=H
  have hB:(∑ j∈bad,f j)≤1/4:=by
    by_contra! hh
    have hh2:=mul_lt_mul_of_pos_left hh (show 0<4*(r:ℝ) by positivity)
    nlinarith only [hh2,HB,hR]
  change _≤∑ j∈good,f j
  linarith only [Hmass,hB]

end YangEvenCuts
