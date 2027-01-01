import YangEvenCuts.StringDeflateLocalWeight
import YangEvenCuts.SectorPairedGeneral
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 950000
variable {n m:ℕ}

theorem stringMask_free_erase (M:Finset (Fin (2*n))) (hM:∀ j∈M,subsetMate j∉M) (hM2:M.card=2):
    ∃ i h:Fin n,i≠h∧sectorFreePlanes M=((Finset.univ:Finset (Fin n)).erase i).erase h:=by
  have H:(sectorUsedPlanes M).card=2:=(sectorUsed_card M hM).trans hM2
  obtain ⟨i,h,hne,he⟩:=Finset.card_eq_two.mp H
  refine ⟨i,h,hne,?_⟩
  unfold sectorFreePlanes
  rw [he]
  ext j
  simp [and_comm]

theorem stringLocalWeights_c_bounds (e:Fin m↪Fin n) (S:Finset (Fin n)) (t:Fin n→ℝ)
    (he:(Finset.univ:Finset (Fin m)).map e=S) (hm:4≤m) (ht:∀ i,0≤t i)
    (hM:1/4≤∑ j∈S,t j) (d:ℝ) (hd:0≤d)
    (hdev:subsetDeviation S ((∑ j∈S,t j)/(m:ℝ)) t≤d^2)
    (j:ℕ) (hj:j≤m):
    let v:=inversePairForm (fun i=>Real.sqrt (stringLocalWeights e S t i))
    0≤1-stringC v j^2∧1-stringC v j^2≤32*Real.exp 2*(j:ℝ)^2*d^2:=by
  dsimp only
  have hS:S.card=m:=by rw [←he,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  have hM0:0<∑ j∈S,t j:=by linarith
  rw [stringLocalWeights_c_sq e S t he (by omega) ht hM0 j hj]
  have H:=subsetElem_renormalize S t (by omega) (fun i _=>ht i) _ hM0 rfl j (by omega)
  dsimp only at H
  rw [hS] at H
  refine ⟨H.1,H.2.trans ?_⟩
  have H1:=mul_le_mul_of_nonneg_left hdev (show 0≤2*Real.exp 2*(j:ℝ)^2 by positivity)
  have H2:=div_le_div_of_nonneg_right H1 (sq_nonneg (∑ j∈S,t j))
  have Hm:1/16≤(∑ j∈S,t j)^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0≤(∑ j∈S,t j)+1/4 by linarith)]
  have H3:=div_le_div_of_nonneg_left (show 0≤2*Real.exp 2*(j:ℝ)^2*d^2 by positivity) (by norm_num:0<(1:ℝ)/16) Hm
  linarith only [H2,H3]

theorem stringLocal_c_nonzero_power (v:Form (2*m) 2) (j:ℕ) (hm:0<m) (hj:j≤m)
    (h:0<stringC v j^2):0<normSq (twoPower v j):=by
  have H:=stringC_sq v j hm hj
  by_contra! hn
  have he:normSq (twoPower v j)=0:=le_antisymm hn (normSq_nonneg _)
  rw [he,zero_div] at H
  linarith

theorem stringDeflate_cost_bound (B ε c b:ℝ) (hB:0≤B) (hε:0≤ε) (hε1:ε<1)
    (hc:1-ε≤c^2) (hb:1-ε≤b^2):
    (1/c^2)*((B+1-b^2)/b^2)≤(B+ε)/(1-ε)^2:=by
  have hc0:0<c^2:=by linarith
  have hb0:0<b^2:=by linarith
  have hD:0<1-ε:=by linarith
  have H1:(B+1-b^2)/b^2≤(B+ε)/(1-ε):=
    (div_le_div_of_nonneg_right (by linarith) hb0.le).trans (div_le_div_of_nonneg_left (by positivity) hD hb)
  have H2:1/c^2≤1/(1-ε):=div_le_div_of_nonneg_left (by positivity) hD hc
  have HH:=mul_le_mul_of_nonneg_left H1 (show 0≤1/c^2 by positivity)
  have HH':=mul_le_mul_of_nonneg_right H2 (show 0≤(B+ε)/(1-ε) by positivity)
  exact HH.trans (HH'.trans_eq (by rw [pow_two,div_mul_eq_mul_div]; field_simp <;> ring))

theorem stringBlock_deflate_uniform (n p k t':ℕ) (hn:n=k+p+t'+2) (hn6:6≤n)
    (M:Finset (Fin (2*n))) (hM:∀ j∈M,subsetMate j∉M) (hM2:M.card=2)
    (t:Fin n→ℝ) (ht:∀ i,0≤t i) (htsum:∑ i,t i=1)
    (x:PlaneFock n) (hx:∀ S,x S≠0→subsetSingles S=M∧S.card=M.card+2*p)
    (htan:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (t i))) p) (gradeEmbed u)) x=0)
    (hpk:0<p+k) (d:ℝ) (hd: d=Real.sqrt (subsetDeviation Finset.univ (1/(n:ℝ)) t))
    (hdsmall:d≤1/8) (hkδ:4*(k:ℝ)*d≤1)
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1/2)
    (hsmall:32*Real.exp 2*((p+k:ℕ):ℝ)^2*d^2≤ε):
    let α:=8*Real.exp 1*(k:ℝ)*d+68*Real.exp 2*(k:ℝ)^2*d^2
    ‖wedgeFock (subsetQ t k) x‖^2≤
      (1+α)*(((p:ℝ)+1)*((t':ℝ)+1)/(((k:ℝ)+p+1)*((k:ℝ)+t'+1)))*
      yang k (p+1) (t'+1)*((stringB (n-2) p k+ε)/(1-ε)^2)*‖x‖^2:=by
  classical
  let S:=sectorFreePlanes M
  have hS:S.card=n-2:=by
    unfold S
    rw [sectorFree_card M hM,hM2]
  obtain ⟨i,h,hne,hS'⟩:=stringMask_free_erase M hM hM2
  obtain ⟨e,he⟩:=stringLocal_embedding_exists S hS
  let mass:=∑ j∈S,t j
  have hd0:0≤d:=by rw [hd]; exact Real.sqrt_nonneg _
  have hd2:d^2=subsetDeviation Finset.univ (1/(n:ℝ)) t:=by
    rw [hd,Real.sq_sqrt]
    unfold subsetDeviation
    positivity
  have hremain:=subset_remaining_center (Finset.univ:Finset (Fin n)) t i h (Finset.mem_univ _) (Finset.mem_univ _) hne (by simpa using hn6) htsum
  dsimp only at hremain
  rw [←hS',←show S=sectorFreePlanes M from rfl,Finset.card_univ,Fintype.card_fin,←hd,hS] at hremain
  change |mass-(1-2/(n:ℝ))|≤2*d∧subsetDeviation S (mass/((n-2:ℕ):ℝ)) t≤d^2 at hremain
  have hnR:(6:ℝ)≤n:=by exact_mod_cast hn6
  have hm4:1/4≤mass:=by
    have H:2/(n:ℝ)≤1/2:=(div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith only [H,hdsmall,(abs_le.mp hremain.1).1]
  have hmpos:0<mass:=by linarith
  let v:=inversePairForm (fun i=>Real.sqrt (stringLocalWeights e S t i))
  have hv:IsUnit v:=stringLocalWeights_unit e S t he ht hmpos
  have hvform:v=((Real.sqrt mass:ℝ):ℂ)⁻¹ • inversePairForm (fun i=>Real.sqrt (t (e i))):=stringLocalWeights_form e S t ht hmpos
  have Hc(j:ℕ) (hj:j≤p+k):0≤1-stringC v j^2∧1-stringC v j^2≤ε:=by
    have H:=stringLocalWeights_c_bounds e S t he (by omega) ht hm4 d hd0 hremain.2 j (by omega)
    dsimp only at H
    have Hj:(j:ℝ)≤p+k:=by exact_mod_cast hj
    have Hpow:=pow_le_pow_left₀ (show 0≤(j:ℝ) by positivity) Hj 2
    have Hmul:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hpow (show 0≤32*Real.exp 2 by positivity)) (sq_nonneg d)
    exact ⟨H.1,H.2.trans (Hmul.trans (by simpa using hsmall))⟩
  have Hpos(j:ℕ) (hj:j≤p+k):0<normSq (twoPower v j):=stringLocal_c_nonzero_power v _ (by omega) (by omega) (by have H:=(Hc j hj).2; linarith)
  have hG:0<subsetElem Finset.univ t k:=by
    have H:=subsetElem_relative (Finset.univ:Finset (Fin n)) (by simpa using (show 4≤n by omega)) t (fun i _=>ht i) htsum k (by simpa using (show k≤n by omega))
    simp only [Finset.card_univ,Fintype.card_fin,←hd] at H
    have hsmall':2*Real.exp 2*(k:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤1/2:=by
      rw [←hd2]
      have HH:=pow_le_pow_left₀ (show 0≤(k:ℝ) by positivity) (show (k:ℝ)≤((p+k:ℕ):ℝ) by exact_mod_cast (show k≤p+k by omega)) 2
      nlinarith only [hsmall,hε1,mul_nonneg (show 0≤30*Real.exp 2 by positivity) (mul_nonneg (sq_nonneg (k:ℝ)) (sq_nonneg d)),mul_nonneg (show 0≤32*Real.exp 2 by positivity) (mul_nonneg (sub_nonneg.mpr HH) (sq_nonneg d))]
    have HF:0<(n.choose k:ℝ)*(1/(n:ℝ))^k:=by positivity [show 0<(n.choose k:ℝ) by exact_mod_cast Nat.choose_pos (by omega)]
    by_contra! H0
    have Hzero:=le_antisymm H0 (subsetElem_nonneg _ _ (fun i _=>ht i) _)
    rw [Hzero,zero_div,sub_zero] at H
    linarith only [H.2,hsmall']
  have hglobal:0<normSq (twoPower (inversePairForm (fun i=>Real.sqrt (t i))) k):=by rw [subset_power_normSq t ht k]; positivity
  have H:=stringBlock_deflate e M he p k (by omega) (by omega) hpk (fun i=>Real.sqrt (t i)) _ (inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hmpos).ne')) hglobal v hvform hv
    (Hpos p (by omega)) (Hpos k (by omega)) (Hpos (p+k) (by omega)) x hM hM2 hx htan
  dsimp only at H ⊢
  change ‖wedgeFock (subsetQ t k) x‖^2≤sectorNormSq S k (fun I=>subsetQ t k (pairCoords I))*
    (yang k p (n-2-p-k)/(stringC v k)^2)*((stringB (n-2) p k+1-(stringC v (p+k)/stringC v p)^2)/(stringC v (p+k)/stringC v p)^2)*‖x‖^2 at H
  rw [stringLocal_avoid_mass _ t ht k hG,show n-2-p-k=t' by omega] at H
  let β:=((n:ℝ)-k)*((n:ℝ)-k-1)/((n:ℝ)*((n:ℝ)-1))
  let α:=8*Real.exp 1*(k:ℝ)*d+68*Real.exp 2*(k:ℝ)^2*d^2
  have hβ:0≤β:=by
    unfold β
    have H:((k+1:ℕ):ℝ)≤n:=by exact_mod_cast (show k+1≤n by omega)
    push_cast at H
    positivity [show 0≤(n:ℝ)-k-1 by linarith,show 0≤(n:ℝ)-k by linarith,show 0≤(n:ℝ)-1 by linarith]
  have hsmall':2*Real.exp 2*(k:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤1/2:=by
    rw [←hd2]
    have HH:=pow_le_pow_left₀ (show 0≤(k:ℝ) by positivity) (show (k:ℝ)≤((p+k:ℕ):ℝ) by exact_mod_cast (show k≤p+k by omega)) 2
    nlinarith only [hsmall,hε1,mul_nonneg (show 0≤30*Real.exp 2 by positivity) (mul_nonneg (sq_nonneg (k:ℝ)) (sq_nonneg d)),mul_nonneg (show 0≤32*Real.exp 2 by positivity) (mul_nonneg (sub_nonneg.mpr HH) (sq_nonneg d))]
  have HA:=subset_omission_ratio (Finset.univ:Finset (Fin n)) t i h (Finset.mem_univ _) (Finset.mem_univ _) hne
    (by simpa using hn6) htsum (fun i _=>ht i) k (by simpa using (show k≤n-2 by omega)) (by simpa [hd] using hdsmall)
    (by simpa [hd] using hkδ) (by simpa using hsmall')
  dsimp only at HA
  simp only [←hS',Finset.card_univ,Fintype.card_fin,←hd,←pow_two] at HA
  have hA:subsetElem S t k/subsetElem Finset.univ t k≤β*(1+α):=by
    change |subsetElem S t k/subsetElem Finset.univ t k-β|≤β*α at HA
    nlinarith only [(abs_le.mp HA).2]
  let b:=stringC v (p+k)/stringC v p
  have hbc:1-ε≤b^2:=by
    unfold b
    rw [div_pow]
    have hP:0<stringC v p^2:=by have H:=(Hc p (by omega)).2; linarith
    apply (le_div_iff₀ hP).mpr
    have H1: stringC v p^2≤1:=by linarith only [(Hc p (by omega)).1]
    have H2:=mul_le_mul_of_nonneg_left H1 (show 0≤1-ε by linarith)
    linarith only [H2,(Hc (p+k) le_rfl).2]
  have hC:1-ε≤stringC v k^2:=by linarith only [(Hc k (by omega)).2]
  have hB:0≤stringB (n-2) p k:=by
    unfold stringB
    have H:((n-2:ℕ):ℝ)≥2:=by exact_mod_cast (show 2≤n-2 by omega)
    positivity [show 0≤((n-2:ℕ):ℝ)-1 by linarith]
  have hcoeff:=stringDeflate_cost_bound (stringB (n-2) p k) ε (stringC v k) b hB hε (by linarith) hC hbc
  have hcost:(yang k p t'/(stringC v k)^2)*((stringB (n-2) p k+1-b^2)/b^2)≤yang k p t'*((stringB (n-2) p k+ε)/(1-ε)^2):=by
    have HH:=mul_le_mul_of_nonneg_left hcoeff (yang_pos k p t').le
    convert HH using 1
    ring
  have hr:0≤subsetElem S t k/subsetElem Finset.univ t k:=div_nonneg (subsetElem_nonneg _ _ (fun i _=>ht i) _) hG.le
  have HH:=mul_le_mul_of_nonneg_left hcost hr
  have HHH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (yang_pos k p t').le) (show 0≤(stringB (n-2) p k+ε)/(1-ε)^2 by positivity)
  have Hprod:β*yang k p t'=yang k (p+1) (t'+1)*(((p:ℝ)+1)*((t':ℝ)+1)/(((k:ℝ)+p+1)*((k:ℝ)+t'+1))):=by
    have H:=stringDeflate_avoid_ratio k p t'
    have hnR:(n:ℝ)=k+p+t'+2:=by exact_mod_cast hn
    unfold β
    rw [hnR]
    have H':((k:ℝ)+p+t'+2)-k=(p:ℝ)+t'+2:=by ring
    rw [H']
    have H'':((p:ℝ)+t'+2)-1=(p:ℝ)+t'+1:=by ring
    rw [H'',show (k:ℝ)+p+t'+2-1=(k:ℝ)+p+t'+1 by ring]
    have HH:=mul_div_cancel_right₀ (yang k p t') (yang_pos k (p+1) (t'+1)).ne'
    field_simp [ne_of_gt (yang_pos k (p+1) (t'+1))] at H ⊢
    nlinarith only [H]
  refine H.trans ?_
  calc
    _≤_:=mul_le_mul_of_nonneg_right (by convert HH using 1 <;> ring) (sq_nonneg ‖x‖)
    _≤(β*(1+α)*yang k p t'*((stringB (n-2) p k+ε)/(1-ε)^2))*‖x‖^2:=mul_le_mul_of_nonneg_right (by convert HHH using 1 <;> ring) (sq_nonneg ‖x‖)
    _=_:=by rw [show β*(1+α)*yang k p t'= (1+α)*(β*yang k p t') by ring,Hprod]; ring

end YangEvenCuts
