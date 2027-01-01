import YangEvenCuts.SectorPairedBridge
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {ι:Type*} [DecidableEq ι]

theorem sector_paired_eq_split (S:Finset ι) (f:ι) (hf:f∉S) (a b t:ℕ)
    (ht:0<t) (hcard:S.card+1=(a+1)+(b+1)+t)
    (x y:Finset ι→ℂ)
    (hx:0<sectorNormSq (insert f S) (a+1) x) (hy:0<sectorNormSq (insert f S) (b+1) y)
    (he:sectorNormSq (insert f S) (a+1+(b+1)) (sectorMul (a+1) x y)=
      yang (a+1) (b+1) t*sectorNormSq (insert f S) (a+1) x*sectorNormSq (insert f S) (b+1) y):
    let x₁:=fun I=>x (insert f I)
    let y₁:=fun I=>y (insert f I)
    let N:ℝ:=(a:ℝ)+1+((b:ℝ)+1)+t
    sectorNormSq S a x₁=((a:ℝ)+1)/N*sectorNormSq (insert f S) (a+1) x ∧
    sectorNormSq S b y₁=((b:ℝ)+1)/N*sectorNormSq (insert f S) (b+1) y ∧
    0<sectorNormSq S a x₁ ∧ 0<sectorNormSq S b y₁ ∧ 0<sectorNormSq S (a+1) x ∧ 0<sectorNormSq S (b+1) y ∧
    sectorNormSq S (a+1+b) (sectorMul (a+1) x y₁)=yang (a+1) b t*sectorNormSq S (a+1) x*sectorNormSq S b y₁ ∧
    sectorNormSq S (a+(b+1)) (sectorMul a x₁ y)=yang a (b+1) t*sectorNormSq S a x₁*sectorNormSq S (b+1) y:=by
  dsimp only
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
  have hc:S.card+1=(a+1)+(b+1)+t:=by omega
  have hA₀:0≤A₀:=sectorNormSq_nonneg _ _ _
  have hA₁:0≤A₁:=sectorNormSq_nonneg _ _ _
  have hC₀:0≤C₀:=sectorNormSq_nonneg _ _ _
  have hC₁:0≤C₁:=sectorNormSq_nonneg _ _ _
  have hp:0≤p:=sectorNormSq_nonneg _ _ _
  have hq:0≤q:=sectorNormSq_nonneg _ _ _
  have hv:0≤v:=sectorNormSq_nonneg _ _ _
  have hL:0<L:=yang_pos _ _ _
  have hp0:p≤L*((R+B+T)*T/((B+T)*(R+T))*A₀*C₀):=by
    obtain ⟨c,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:t≠0)
    have H:=sector_paired_bound S (a+1) (b+1) c (by omega) x y
    change p≤yang (a+1) (b+1) c*A₀*C₀ at H
    rw [sector_yang_ratio_t] at H
    convert H using 1
    unfold R B T L
    push_cast
    ring
  have hq0:q≤L*((R+B+T)*B/((R+B)*(B+T))*A₀*C₁):=by
    have H:=sector_paired_bound S (a+1) b t (by omega) x y₁
    change q≤yang (a+1) b t*A₀*C₁ at H
    rw [sector_yang_ratio_s] at H
    convert H using 1
    unfold R B T L
    push_cast
    ring
  have hv0:v≤L*((R+B+T)*R/((R+B)*(R+T))*A₁*C₀):=by
    have H:=sector_paired_bound S a (b+1) t (by omega) x₁ y
    rw [show a+(b+1)=a+1+b by omega] at H
    change v≤yang a (b+1) t*A₁*C₀ at H
    rw [sector_yang_ratio_r] at H
    convert H using 1
    unfold R B T L
    push_cast
    ring
  have hsplit:sectorNormSq (insert f S) (a+1+(b+1)) (sectorMul (a+1) x y) =
    p+sectorNormSq S (a+1+b) (fun K=>sectorMul (a+1) x y₁ K+sectorMul a x₁ y K):=by
    rw [show a+1+(b+1)=a+1+b+1 by omega,sectorNormSq_insert S f hf]
    change p+_ = _
    congr 1
    apply sectorNormSq_eq
    intro K hK
    exact sectorMul_insert K f (fun H=>hf ((Finset.mem_powersetCard.mp hK).1 H)) a x y
  rw [hsplit,sectorNormSq_insert S f hf,sectorNormSq_insert S f hf] at he
  change p+_ = L*(A₀+A₁)*(C₀+C₁) at he
  have htri:=sectorNormSq_add S (a+1+b) (sectorMul (a+1) x y₁) (sectorMul a x₁ y)
  change _≤(Real.sqrt q+Real.sqrt v)^2 at htri
  have hnum:=sector_paired_numeric_scaled R B T A₀ A₁ C₀ C₁ L p q v
    (by unfold R; positivity) (by unfold B; positivity) (by unfold T; positivity) hA₀ hA₁ hC₀ hC₁ hL hp hq hv hp0 hq0 hv0
  have heq:p+(Real.sqrt q+Real.sqrt v)^2=L*(A₀+A₁)*(C₀+C₁):=by
    apply le_antisymm hnum
    rw [←he]
    exact add_le_add_right htri p
  rw [sectorNormSq_insert S f hf] at hx hy
  change 0<A₀+A₁ at hx
  change 0<C₀+C₁ at hy
  obtain ⟨hA₁eq,hC₁eq,hA₀pos,hA₁pos,hC₀pos,hC₁pos,hpeq,hqeq,hveq⟩:=
    sector_paired_numeric_scaled_eq R B T A₀ A₁ C₀ C₁ L p q v
      (by unfold R; positivity) (by unfold B; positivity) (by unfold T; positivity) hA₀ hA₁ hC₀ hC₁ hL hp hq hv hx hy hp0 hq0 hv0 heq
  rw [sectorNormSq_insert S f hf,sectorNormSq_insert S f hf]
  refine ⟨hA₁eq,hC₁eq,hA₁pos,hC₁pos,hA₀pos,hC₀pos,?_,?_⟩
  · change q=_
    rw [hqeq,sector_yang_ratio_s]
    unfold R B T L A₀ C₁
    push_cast
    ring
  · rw [show a+(b+1)=a+1+b by omega]
    change v=_
    rw [hveq,sector_yang_ratio_r]
    unfold R B T L A₁ C₀
    push_cast
    ring

end YangEvenCuts
