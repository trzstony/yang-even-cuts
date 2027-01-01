import YangEvenCuts.SectorPairedNumeric
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {ι:Type*} [DecidableEq ι]

theorem sector_yang_ratio_t (r s t:ℕ):
    yang r s t=yang r s (t+1)*(((r:ℝ)+s+t+1)*((t:ℝ)+1)/(((s:ℝ)+t+1)*((r:ℝ)+t+1))):=by
  have h:=sector_yang_dec_third r s t
  have H:yang r s (t+1)≠0:=(yang_pos _ _ _).ne'
  rw [(div_eq_iff H).mp h]
  ring

theorem sector_yang_ratio_s (r s t:ℕ):
    yang r s t=yang r (s+1) t*(((r:ℝ)+s+t+1)*((s:ℝ)+1)/(((s:ℝ)+t+1)*((r:ℝ)+s+1))):=by
  rw [yang_swap₂₃ r s t,yang_swap₂₃ r (s+1) t,sector_yang_ratio_t]
  ring

theorem sector_yang_ratio_r (r s t:ℕ):
    yang r s t=yang (r+1) s t*(((r:ℝ)+s+t+1)*((r:ℝ)+1)/(((r:ℝ)+t+1)*((r:ℝ)+s+1))):=by
  rw [yang_swap₁₂ r s t,yang_swap₁₂ (r+1) s t,sector_yang_ratio_s]
  ring

theorem sectorMul_zero (x y:Finset ι→ℂ) (K:Finset ι):
    sectorMul 0 x y K=x ∅*y K:=by simp [sectorMul]

theorem sectorMul_top (x y:Finset ι→ℂ) (K:Finset ι):
    sectorMul K.card x y K=x K*y ∅:=by simp [sectorMul]

theorem sectorNormSq_zero_left (S:Finset ι) (r:ℕ) (x y:Finset ι→ℂ):
    sectorNormSq S r (sectorMul 0 x y)=sectorNormSq S 0 x*sectorNormSq S r y:=by
  unfold sectorNormSq
  simp only [sectorMul_zero,norm_mul,mul_pow,Finset.powersetCard_zero,Finset.sum_singleton,Finset.mul_sum]

theorem sectorNormSq_zero_right (S:Finset ι) (r:ℕ) (x y:Finset ι→ℂ):
    sectorNormSq S r (sectorMul r x y)=sectorNormSq S r x*sectorNormSq S 0 y:=by
  unfold sectorNormSq
  simp only [Finset.powersetCard_zero,Finset.sum_singleton,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro K hK
  rw [←(Finset.mem_powersetCard.mp hK).2,sectorMul_top,norm_mul,mul_pow]

theorem sector_paired_bound (S:Finset ι) :
    ∀ r s t:ℕ,S.card=r+s+t→∀ x y:Finset ι→ℂ,
      sectorNormSq S (r+s) (sectorMul r x y)≤
        yang r s t*sectorNormSq S r x*sectorNormSq S s y:=by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro r s t hc x y
    simp only [Finset.card_empty] at hc
    have hr:r=0:=by omega
    have hs:s=0:=by omega
    subst r; subst s
    rw [yang_zero,one_mul,zero_add,sectorNormSq_zero_left]
  | insert f S hf ih =>
    intro r s t hcard x y
    by_cases hr:r=0
    · subst r; rw [yang_zero,one_mul,zero_add,sectorNormSq_zero_left]
    by_cases hs:s=0
    · subst s; rw [yang_swap₁₂, yang_zero,one_mul,add_zero,sectorNormSq_zero_right]
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hr
    obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hs
    let R:ℝ:=(a:ℝ)+1
    let B:ℝ:=(b:ℝ)+1
    let T:ℝ:=(t:ℝ)
    let L:=yang (a+1) (b+1) t
    let x₁:=fun I:Finset ι=>x (insert f I)
    let y₁:=fun I:Finset ι=>y (insert f I)
    let A₀:=sectorNormSq S (a+1) x
    let A₁:=sectorNormSq S a x₁
    let C₀:=sectorNormSq S (b+1) y
    let C₁:=sectorNormSq S b y₁
    let p:=sectorNormSq S (a+1+(b+1)) (sectorMul (a+1) x y)
    let q:=sectorNormSq S (a+1+b) (sectorMul (a+1) x y₁)
    let v:=sectorNormSq S (a+1+b) (sectorMul a x₁ y)
    have hc:S.card+1=(a+1)+(b+1)+t:=by rw [Finset.card_insert_of_notMem hf] at hcard; omega
    have hA₀:0≤A₀:=sectorNormSq_nonneg _ _ _
    have hA₁:0≤A₁:=sectorNormSq_nonneg _ _ _
    have hC₀:0≤C₀:=sectorNormSq_nonneg _ _ _
    have hC₁:0≤C₁:=sectorNormSq_nonneg _ _ _
    have hp:0≤p:=sectorNormSq_nonneg _ _ _
    have hq:0≤q:=sectorNormSq_nonneg _ _ _
    have hv:0≤v:=sectorNormSq_nonneg _ _ _
    have hL:0<L:=yang_pos _ _ _
    have hp0:p≤L*((R+B+T)*T/((B+T)*(R+T))*A₀*C₀):=by
      by_cases ht:t=0
      · subst t
        have hpz:p=0:=sectorNormSq_over _ _ _ (by omega)
        rw [hpz]
        positivity
      · obtain ⟨c,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ht
        have H:=ih (a+1) (b+1) c (by omega) x y
        change p≤yang (a+1) (b+1) c*A₀*C₀ at H
        rw [sector_yang_ratio_t] at H
        convert H using 1
        unfold R B T L
        push_cast
        ring
    have hq0:q≤L*((R+B+T)*B/((R+B)*(B+T))*A₀*C₁):=by
      have H:=ih (a+1) b t (by omega) x y₁
      change q≤yang (a+1) b t*A₀*C₁ at H
      rw [sector_yang_ratio_s] at H
      convert H using 1
      unfold R B T L
      push_cast
      ring
    have hv0:v≤L*((R+B+T)*R/((R+B)*(R+T))*A₁*C₀):=by
      have H:=ih a (b+1) t (by omega) x₁ y
      rw [show a+(b+1)=a+1+b by omega] at H
      change v≤yang a (b+1) t*A₁*C₀ at H
      rw [sector_yang_ratio_r] at H
      convert H using 1
      unfold R B T L
      push_cast
      ring
    have hnum:=sector_paired_numeric_scaled R B T A₀ A₁ C₀ C₁ L p q v
      (by unfold R; positivity) (by unfold B; positivity) (by unfold T; positivity) hA₀ hA₁ hC₀ hC₁ hL hp hq hv hp0 hq0 hv0
    have hsplit:sectorNormSq (insert f S) (a+1+(b+1)) (sectorMul (a+1) x y) =
      p+sectorNormSq S (a+1+b) (fun K=>sectorMul (a+1) x y₁ K+sectorMul a x₁ y K):=by
      rw [show a+1+(b+1)=a+1+b+1 by omega,sectorNormSq_insert S f hf]
      change p+_ = _
      congr 1
      apply sectorNormSq_eq
      intro K hK
      exact sectorMul_insert K f (fun H=>hf ((Finset.mem_powersetCard.mp hK).1 H)) a x y
    rw [hsplit,sectorNormSq_insert S f hf,sectorNormSq_insert S f hf]
    change p+_≤L*(A₀+A₁)*(C₀+C₁)
    have htri:=sectorNormSq_add S (a+1+b) (sectorMul (a+1) x y₁) (sectorMul a x₁ y)
    change _≤(Real.sqrt q+Real.sqrt v)^2 at htri
    exact (add_le_add_right htri p).trans hnum

end YangEvenCuts
