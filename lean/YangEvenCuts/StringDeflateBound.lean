import YangEvenCuts.StringDeflateOperator
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n m:ℕ}

theorem stringQ_wedge_perp (v:Form (2*m) 2) (hv:IsUnit v) (hm:2≤m) (p k:ℕ) (h:p+k≤m) (hpk:0<p+k)
    (hp:0<normSq (twoPower v p)) (hk:0<normSq (twoPower v k)) (hmk:0<normSq (twoPower v (p+k)))
    (g:PlaneFock m) (hg:g∈stringGrade m p) (hperp:Inner.inner ℂ (subsetPowerF v p) g=0):
    let b:=stringC v (p+k)/stringC v p
    ‖wedgeFock (gradeEmbed (Q v k)) g‖^2≤
      (yang k p (m-p-k)/(stringC v k)^2)*((stringB m p k+1-b^2)/b^2)*‖g‖^2:=by
  let b:=stringC v (p+k)/stringC v p
  let C:=stringC v k
  let D:=Real.sqrt (yang k p (m-p-k))
  have hC:0<C:=stringC_pos v k (by omega) (by omega) hk
  have hD:0<D:=Real.sqrt_pos.mpr (yang_pos _ _ _)
  have H:=stringMap_perp_bound v hv hm p k h hpk hp hmk g hg hperp
  dsimp only at H
  rw [stringMap_normalized_operator v p k (by omega) h hk g,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hC.le hD.le),mul_pow,div_pow] at H
  change C^2/D^2*‖wedgeFock (gradeEmbed (Q v k)) g‖^2≤_ at H
  have HC:0<C^2/D^2:=by positivity
  have H':‖wedgeFock (gradeEmbed (Q v k)) g‖^2≤(((stringB m p k+1-b^2)/b^2)*‖g‖^2)/(C^2/D^2):=(le_div_iff₀ HC).mpr (by rw [mul_comm]; exact H)
  have hDsq:D^2=yang k p (m-p-k):=Real.sq_sqrt (yang_pos _ _ _).le
  refine H'.trans_eq ?_
  rw [←hDsq]
  change ((stringB m p k+1-b^2)/b^2*‖g‖^2)/(C^2/D^2)=D^2/C^2*((stringB m p k+1-b^2)/b^2)*‖g‖^2
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  ring

theorem stringQ_scaled_wedge_perp (v:Form (2*m) 2) (hv:IsUnit v) (hm:2≤m) (p k:ℕ) (h:p+k≤m) (hpk:0<p+k)
    (hp:0<normSq (twoPower v p)) (hk:0<normSq (twoPower v k)) (hmk:0<normSq (twoPower v (p+k)))
    (g:PlaneFock m) (hg:g∈stringGrade m p) (hperp:Inner.inner ℂ (subsetPowerF v p) g=0)
    (u:PlaneFock m) (lam:ℂ) (hu:u=lam • gradeEmbed (Q v k)):
    let b:=stringC v (p+k)/stringC v p
    ‖wedgeFock u g‖^2≤‖u‖^2*(yang k p (m-p-k)/(stringC v k)^2)*((stringB m p k+1-b^2)/b^2)*‖g‖^2:=by
  have H:=stringQ_wedge_perp v hv hm p k h hpk hp hk hmk g hg hperp
  dsimp only at H ⊢
  rw [hu,wedgeFock_smul_left,norm_smul,mul_pow,norm_smul,subsetQ_norm_general v k hk,mul_one]
  have HH:=mul_le_mul_of_nonneg_left H (sq_nonneg ‖lam‖)
  convert HH using 1
  ring

theorem stringLocalQ_is_scaled (e:Fin m↪Fin n) (z:Fin n→ℝ) (k:ℕ) (c:ℂ) (hc:c≠0)
    (h:0<normSq (twoPower (inversePairForm z) k))
    (v:Form (2*m) 2) (hv:v=c • inversePairForm (fun i=>z (e i)))
    (hk:0<normSq (twoPower v k)):
    ∃ lam:ℂ,stringLocalFock e k (fun I=>gradeEmbed (Q (inversePairForm z) k) (pairCoords I))=
      lam • gradeEmbed (Q v k):=by
  rw [stringLocalQ_scaled e z k h]
  have H:subsetPowerF v k=c^k • subsetPowerF (inversePairForm (fun i=>z (e i))) k:=by rw [hv,subsetPowerF_smul]
  have H':subsetPowerF (inversePairForm (fun i=>z (e i))) k=(c^k)⁻¹ • subsetPowerF v k:=by
    rw [H,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hc),one_smul]
  rw [H',subsetPowerF,←subset_normalizedPower_mul v k hk,smul_smul,smul_smul]
  exact ⟨_,rfl⟩

theorem stringLocalQ_paired_support (z:Fin n→ℝ) (k:ℕ) (U:Finset (Fin (2*n)))
    (hu:gradeEmbed (Q (inversePairForm z) k) U≠0):
    ∃ I:Finset (Fin n),I.card=k∧U=pairCoords I:=by
  unfold Q normForm at hu
  rw [gradeEmbed_at] at hu
  split_ifs at hu with H
  · rw [inversePairForm_twoPower] at hu
    by_contra! hh
    have hzero:embedPaired ((k.factorial:ℂ) • inversePairedMonomial z k) (⟨U,H⟩:DetIndex (2*n) (2*k))=0:=by
      apply embedPaired_zero
      intro I hi
      exact hh I.val I.property (congrArg Subtype.val hi).symm
    simp [hzero] at hu
  · exact False.elim (hu rfl)

theorem stringBlock_deflate (e:Fin m↪Fin n) (M:Finset (Fin (2*n)))
    (he:(Finset.univ:Finset (Fin m)).map e=sectorFreePlanes M)
    (p k:ℕ) (hm:2≤m) (h:p+k≤m) (hpk:0<p+k)
    (z:Fin n→ℝ) (c:ℂ) (hc:c≠0)
    (hglobal:0<normSq (twoPower (inversePairForm z) k))
    (v:Form (2*m) 2) (hv:v=c • inversePairForm (fun i=>z (e i))) (hv1:IsUnit v)
    (hp:0<normSq (twoPower v p)) (hk:0<normSq (twoPower v k)) (hmk:0<normSq (twoPower v (p+k)))
    (x:PlaneFock n) (hM:∀ j∈M,subsetMate j∉M) (hM2:M.card=2)
    (hx:∀ S,x S≠0→subsetSingles S=M∧S.card=M.card+2*p)
    (ht:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm z) p) (gradeEmbed u)) x=0):
    let b:=stringC v (p+k)/stringC v p
    let Qn:=gradeEmbed (Q (inversePairForm z) k)
    ‖wedgeFock Qn x‖^2≤sectorNormSq (sectorFreePlanes M) k (fun I=>Qn (pairCoords I))*
      (yang k p (m-p-k)/(stringC v k)^2)*((stringB m p k+1-b^2)/b^2)*‖x‖^2:=by
  dsimp only
  let Qn:=gradeEmbed (Q (inversePairForm z) k)
  let g:=stringLocalFock e p (fun K=>x (M∪pairCoords K))
  let u:=stringLocalFock e k (fun I=>Qn (pairCoords I))
  obtain ⟨lam,hlam⟩:=stringLocalQ_is_scaled e z k c hc hglobal v hv hk
  have hperp:Inner.inner ℂ (subsetPowerF v p) g=0:=by
    rw [hv,subsetPowerF_smul,inner_smul_left]
    rw [stringLocal_tangent_perp e M he p z x hM hM2 hx ht,mul_zero]
  have H:=stringQ_scaled_wedge_perp v hv1 hm p k h hpk hp hk hmk g (stringGrade_embed p _) hperp u lam hlam
  dsimp only at H
  have Hnorm:‖u‖^2=sectorNormSq (sectorFreePlanes M) k (fun I=>Qn (pairCoords I)):=stringLocalFock_norm e _ he k _
  have Hgnorm:‖g‖^2=‖x‖^2:=stringLocal_block_norm e M he p x hM hx
  have Hmul:‖wedgeFock u g‖^2=‖wedgeFock Qn x‖^2:=stringLocal_block_mul_norm e M he k p Qn x hM (stringLocalQ_paired_support z k) hx
  rw [Hnorm,Hgnorm,Hmul] at H
  exact H

end YangEvenCuts
