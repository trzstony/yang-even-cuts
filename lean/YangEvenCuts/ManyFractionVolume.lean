import YangEvenCuts.FractionMerge

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}
abbrev FractionInput (d:ℕ) := ℝ × Reused.Fk (Fin d)

def fractionSum (L:List (FractionInput d)) : ℝ := (L.map Prod.fst).sum
noncomputable def fractionScaleProd (L:List (FractionInput d)) : ℝ :=
  (L.map (fun p=>(fracNormScale p.1)^d*‖p.2‖^2)).prod

def validFractionInputs (L:List (FractionInput d)) : Prop :=
  ∀ p∈L,0<p.1 ∧ IsEvenFock p.2

noncomputable def fractionWeightedProduct (L:List (FractionInput d)) : Reused.Fk (Fin d) :=
  match L with
  | []=>0
  | [p]=>fockD (fun _=>fractionV p.1) p.2
  | p::q::L=>wedgeFock (fockD (fun _=>fractionV p.1) p.2) (fractionWeightedProduct (q::L))

noncomputable def fractionNormalizedProduct (L:List (FractionInput d)) : Reused.Fk (Fin d) :=
  fockD (fun _=>(fractionV (fractionSum L))⁻¹) (fractionWeightedProduct L)

theorem fractionSum_pos (L:List (FractionInput d)) (h:L≠[]) (hv:validFractionInputs L) :
    0<fractionSum L := by
  cases L with
  | nil => contradiction
  | cons p L =>
    have hpos:0<p.1:=(hv p (by simp)).1
    have hnon:0≤fractionSum L:=List.sum_nonneg (by
      intro a ha
      obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ha
      exact (hv q (List.mem_cons_of_mem _ hq)).1.le)
    change 0<p.1+fractionSum L
    linarith

theorem fractionNormalized_weight (L:List (FractionInput d)) (h₀:0<fractionSum L) (h₁:fractionSum L<1) :
    fockD (fun _=>fractionV (fractionSum L)) (fractionNormalizedProduct L)=fractionWeightedProduct L :=
  fockD_const_inverse _ (fractionV_pos _ h₀ h₁).ne' _

theorem fractionWeighted_even (L:List (FractionInput d)) (hv:validFractionInputs L) :
    IsEvenFock (fractionWeightedProduct L) := by
  induction L with
  | nil => intro S hS; rfl
  | cons p L ih =>
    cases L with
    | nil => exact fockD_even _ _ (hv p (by simp)).2
    | cons q L =>
      apply wedgeFock_even
      · exact fockD_even _ _ (hv p (by simp)).2
      · apply ih
        intro a ha
        exact hv a (List.mem_cons_of_mem _ ha)

theorem fractionNormalized_even (L:List (FractionInput d)) (hv:validFractionInputs L) :
    IsEvenFock (fractionNormalizedProduct L) :=
  fockD_even _ _ (fractionWeighted_even L hv)

theorem fractionNormalized_cons {p:FractionInput d} {L:List (FractionInput d)}
    (h:L≠[]) (h₀:0<fractionSum L) (h₁:fractionSum L<1) :
    fractionNormalizedProduct (p::L)=fractionMerge p.1 (fractionSum L) p.2 (fractionNormalizedProduct L) := by
  unfold fractionMerge
  rw [fractionNormalized_weight L h₀ h₁]
  have he : fractionWeightedProduct (p::L)=wedgeFock
      (fockD (fun _=>fractionV p.1) p.2) (fractionWeightedProduct L) := by
    cases L with
    | nil => contradiction
    | cons q L => rfl
  unfold fractionNormalizedProduct
  rw [he]
  rfl

set_option maxHeartbeats 1000000 in
theorem fractionNormalized_bound (L:List (FractionInput d)) (h:L≠[]) (hv:validFractionInputs L)
    (ht:fractionSum L<1) :
    ‖fractionNormalizedProduct L‖^2≤fractionScaleProd L/(fracNormScale (fractionSum L))^d := by
  induction L with
  | nil => contradiction
  | cons p L ih =>
    have hp:=hv p (by simp)
    cases L with
    | nil =>
      have hsum:fractionSum [p]=p.1:=by simp [fractionSum]
      have hprod:fractionScaleProd [p]=(fracNormScale p.1)^d*‖p.2‖^2:=by simp [fractionScaleProd]
      have hnorm : fractionNormalizedProduct [p]=
          fockD (fun _=>(fractionV p.1)⁻¹) (fockD (fun _=>fractionV p.1) p.2) := by
        unfold fractionNormalizedProduct
        rw [hsum]
        rfl
      rw [hnorm,hprod,hsum]
      have hp1:p.1<1:=by simpa [fractionSum] using ht
      rw [← mul_apply_eq_comp,fockD_mul]
      simp only [inv_mul_cancel₀ (fractionV_pos _ hp.1 hp1).ne',fockD_one,one_apply_eq_self,add_zero,mul_one]
      field_simp [(fracNormScale_pos _ hp1).ne'] <;> exact le_rfl
    | cons q L =>
      let R:=q::L
      have hn:R≠[]:=by simp [R]
      have hvR:validFractionInputs R:=fun a ha=>hv a (List.mem_cons_of_mem _ ha)
      have hR:0<fractionSum R:=fractionSum_pos R hn hvR
      have hs:p.1+fractionSum R<1:=ht
      have hR1:fractionSum R<1:=by linarith [hp.1]
      have hp1:p.1<1:=by linarith
      have hmerge:=fractionMerge_bound p.1 (fractionSum R) hp.1 hR hs p.2
        (fractionNormalizedProduct R) hp.2 (fractionNormalized_even R hvR)
      have hrec:=ih hn hvR hR1
      change ‖fractionNormalizedProduct R‖^2≤fractionScaleProd R/(fracNormScale (fractionSum R))^d at hrec
      change ‖fractionNormalizedProduct (p::R)‖^2≤_
      rw [fractionNormalized_cons hn hR hR1]
      apply hmerge.trans
      apply (mul_le_mul_of_nonneg_left hrec (show 0≤(fracNormScale p.1)^d*
          (fracNormScale (fractionSum R))^d/(fracNormScale (p.1+fractionSum R))^d*‖p.2‖^2 by
        unfold fracNormScale; positivity)).trans
      change _ ≤ ((fracNormScale p.1)^d*‖p.2‖^2*fractionScaleProd R)/(fracNormScale (p.1+fractionSum R))^d
      apply le_of_eq
      field_simp [(fracNormScale_pos _ hR1).ne',(fracNormScale_pos _ hs).ne']
      <;> ring

theorem fractionV_squared_scale (a:ℝ) (ha:0<a) (ha1:a<1) :
    fractionV a^2=fracNormScale (1-a)*fracNormScale a := by
  unfold fractionV fracNormScale
  rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sqrt_mul ha.le]
  simp

theorem manyFraction_volume_squared (L:List (FractionInput d)) (hm:2≤L.length)
    (hv:validFractionInputs L) (ht:fractionSum L=1) :
    ‖fractionWeightedProduct L Finset.univ‖^2≤fractionScaleProd L := by
  cases L with
  | nil => simp at hm
  | cons p R =>
    have hn:R≠[]:=by cases R <;> simp_all [List.length]
    have hp:=hv p (by simp)
    have hvR:validFractionInputs R:=fun a ha=>hv a (List.mem_cons_of_mem _ ha)
    have hR:0<fractionSum R:=fractionSum_pos R hn hvR
    have hs:p.1+fractionSum R=1:=ht
    have hp1:p.1<1:=by linarith
    have hR1:fractionSum R<1:=by linarith [hp.1]
    have hfrac:fractionV (fractionSum R)=fractionV p.1:=by rw [show fractionSum R=1-p.1 by linarith,fractionV_complement]
    have he : fractionWeightedProduct (p::R)=wedgeFock (fockD (fun _=>fractionV p.1) p.2) (fractionWeightedProduct R) := by
      cases R <;> simp_all [fractionWeightedProduct]
    rw [he,← fractionNormalized_weight R hR hR1,hfrac,← fockD_wedge,fockD_apply,fockWeight_const,Finset.card_univ,Fintype.card_fin]
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (fractionV_pos _ hp.1 hp1),mul_pow,← pow_mul,
      Nat.mul_comm d 2,pow_mul,fractionV_squared_scale _ hp.1 hp1,mul_pow]
    have hpairsq:=pow_le_pow_left₀ (norm_nonneg _) (wedgeFock_top_bound p.2 (fractionNormalizedProduct R)) 2
    rw [mul_pow] at hpairsq
    apply (mul_le_mul_of_nonneg_left hpairsq (by unfold fracNormScale; positivity)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (fractionNormalized_bound R hn hvR hR1) (sq_nonneg _))
      (by unfold fracNormScale; positivity)).trans
    change _ ≤ (fracNormScale p.1)^d*‖p.2‖^2*fractionScaleProd R
    rw [show 1-p.1=fractionSum R by linarith]
    field_simp [(fracNormScale_pos _ hR1).ne']
    <;> ring <;> exact le_rfl

end
end YangEvenCuts
