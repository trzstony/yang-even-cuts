import YangEvenCuts.SectorPairedEqualitySplit
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {ι:Type*} [DecidableEq ι]

theorem sector_choose_ratio (n a:ℕ) (ha:a≤n):
    ((a:ℝ)+1)/((n:ℝ)+1)/(n.choose a:ℝ)=1/((n+1).choose (a+1):ℝ):=by
  have hn:0<(n.choose a:ℝ):=by exact_mod_cast Nat.choose_pos ha
  have hk:0<((n+1).choose (a+1):ℝ):=by exact_mod_cast Nat.choose_pos (by omega:a+1≤n+1)
  have H:((n:ℝ)+1)*(n.choose a:ℝ)=((n+1).choose (a+1):ℝ)*((a:ℝ)+1):=by
    exact_mod_cast Nat.add_one_mul_choose_eq n a
  field_simp
  nlinarith only [H]

theorem sector_uniform_eq (S:Finset ι):
    ∀ r s t:ℕ,0<r→0<s→0<t→S.card=r+s+t→∀ x y:Finset ι→ℂ,
      0<sectorNormSq S r x→0<sectorNormSq S s y→
      sectorNormSq S (r+s) (sectorMul r x y)=yang r s t*sectorNormSq S r x*sectorNormSq S s y→
      (∀ I∈S.powersetCard r,‖x I‖^2=sectorNormSq S r x/(S.card.choose r:ℝ)) ∧
      (∀ J∈S.powersetCard s,‖y J‖^2=sectorNormSq S s y/(S.card.choose s:ℝ)):=by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro r s t hr hs ht hcard x y hx hy he
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hr.ne'
    obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hs.ne'
    constructor
    · intro I hI
      obtain ⟨hf,hfi⟩:=Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hI).2]; omega:0<I.card)
      let U:=S.erase hf
      have hfS:hf∈S:=(Finset.mem_powersetCard.mp hI).1 hfi
      have hfu:hf∉U:=Finset.notMem_erase _ _
      have hUS:insert hf U=S:=Finset.insert_erase hfS
      have hUc:U.card+1=(a+1)+(b+1)+t:=by rw [←hUS,Finset.card_insert_of_notMem hfu] at hcard; exact hcard
      let x₁:=fun K:Finset ι=>x (insert hf K)
      let y₁:=fun K:Finset ι=>y (insert hf K)
      have H:=sector_paired_eq_split U hf hfu a b t ht hUc x y (by rw [hUS]; exact hx) (by rw [hUS]; exact hy) (by rw [hUS]; exact he)
      dsimp only at H
      obtain ⟨hXratio,hYratio,hXpos,hYpos,hX0pos,hY0pos,hYeq,hXeq⟩:=H
      rw [hUS] at hXratio
      let J:=I.erase hf
      have hJmem:J∈U.powersetCard a:=by
        apply Finset.mem_powersetCard.mpr
        constructor
        · intro z hz
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,(Finset.mem_powersetCard.mp hI).1 (Finset.mem_erase.mp hz).2⟩
        · rw [Finset.card_erase_of_mem hfi,(Finset.mem_powersetCard.mp hI).2]; omega
      have hIJ:insert hf J=I:=Finset.insert_erase hfi
      have hval:‖x I‖^2=sectorNormSq U a x₁/(U.card.choose a:ℝ):=by
        by_cases ha:a=0
        · subst a
          have hJ:J=∅:=Finset.card_eq_zero.mp ((Finset.mem_powersetCard.mp hJmem).2)
          unfold sectorNormSq
          simp only [Finset.powersetCard_zero,Finset.sum_singleton,Nat.choose_zero_right,Nat.cast_one,div_one]
          unfold x₁
          rw [←hJ,hIJ]
        · have hh:=ih U (Finset.erase_ssubset hfS) a (b+1) t (by omega) (by omega) ht (by omega)
            x₁ y hXpos hY0pos hXeq
          have hh' := hh.1 J hJmem
          change ‖x (insert hf J)‖^2=sectorNormSq U a x₁/(U.card.choose a:ℝ) at hh'
          rw [hIJ] at hh'
          exact hh'
      have hhcard:S.card=U.card+1:=by rw [←hUS,Finset.card_insert_of_notMem hfu]
      have hN:((a:ℝ)+1+((b:ℝ)+1)+t)=(U.card:ℝ)+1:=by exact_mod_cast (by omega: a+1+(b+1)+t=U.card+1)
      rw [hval,show sectorNormSq U a x₁=((a:ℝ)+1)/((a:ℝ)+1+((b:ℝ)+1)+t)*sectorNormSq S (a+1) x from hXratio,hN,hhcard]
      have hch:=sector_choose_ratio U.card a (by omega)
      rw [mul_div_assoc,←mul_div_assoc _ _ _,mul_comm (((a:ℝ)+1)/((U.card:ℝ)+1)) (sectorNormSq S (a+1) x),mul_div_assoc, hch]; simp [Nat.succ_eq_add_one,div_eq_mul_inv]
    · intro I hI
      obtain ⟨hf,hfi⟩:=Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hI).2]; omega:0<I.card)
      let U:=S.erase hf
      have hfS:hf∈S:=(Finset.mem_powersetCard.mp hI).1 hfi
      have hfu:hf∉U:=Finset.notMem_erase _ _
      have hUS:insert hf U=S:=Finset.insert_erase hfS
      have hUc:U.card+1=(a+1)+(b+1)+t:=by rw [←hUS,Finset.card_insert_of_notMem hfu] at hcard; exact hcard
      let y₁:=fun K:Finset ι=>y (insert hf K)
      have H:=sector_paired_eq_split U hf hfu a b t ht hUc x y (by rw [hUS]; exact hx) (by rw [hUS]; exact hy) (by rw [hUS]; exact he)
      dsimp only at H
      obtain ⟨hXratio,hYratio,hXpos,hYpos,hX0pos,hY0pos,hYeq,hXeq⟩:=H
      rw [hUS] at hYratio
      let J:=I.erase hf
      have hJmem:J∈U.powersetCard b:=by
        apply Finset.mem_powersetCard.mpr
        constructor
        · intro z hz
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,(Finset.mem_powersetCard.mp hI).1 (Finset.mem_erase.mp hz).2⟩
        · rw [Finset.card_erase_of_mem hfi,(Finset.mem_powersetCard.mp hI).2]; omega
      have hIJ:insert hf J=I:=Finset.insert_erase hfi
      have hval:‖y I‖^2=sectorNormSq U b y₁/(U.card.choose b:ℝ):=by
        by_cases hb:b=0
        · subst b
          have hJ:J=∅:=Finset.card_eq_zero.mp ((Finset.mem_powersetCard.mp hJmem).2)
          unfold sectorNormSq
          simp only [Finset.powersetCard_zero,Finset.sum_singleton,Nat.choose_zero_right,Nat.cast_one,div_one]
          unfold y₁
          rw [←hJ,hIJ]
        · have hh:=ih U (Finset.erase_ssubset hfS) (a+1) b t (by omega) (by omega) ht (by omega)
            x y₁ hX0pos hYpos hYeq
          have hh' := hh.2 J hJmem
          change ‖y (insert hf J)‖^2=sectorNormSq U b y₁/(U.card.choose b:ℝ) at hh'
          rw [hIJ] at hh'
          exact hh'
      have hhcard:S.card=U.card+1:=by rw [←hUS,Finset.card_insert_of_notMem hfu]
      have hN:((a:ℝ)+1+((b:ℝ)+1)+t)=(U.card:ℝ)+1:=by exact_mod_cast (by omega: a+1+(b+1)+t=U.card+1)
      rw [hval,show sectorNormSq U b y₁=((b:ℝ)+1)/((a:ℝ)+1+((b:ℝ)+1)+t)*sectorNormSq S (b+1) y from hYratio,hN,hhcard]
      have hch:=sector_choose_ratio U.card b (by omega)
      rw [mul_div_assoc,←mul_div_assoc _ _ _,mul_comm (((b:ℝ)+1)/((U.card:ℝ)+1)) (sectorNormSq S (b+1) y),mul_div_assoc,hch]; simp [Nat.succ_eq_add_one,div_eq_mul_inv]

end YangEvenCuts
