import YangEvenCuts.SectorPhaseConnectivity
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 750000
variable {ι:Type*} [DecidableEq ι]

def phaseUnit (S:Finset ι) (r:ℕ) (X:Finset ι→ℂ):Prop:=
  ∀ I:Finset ι,I⊆S→I.card=r→‖X I‖=1

theorem phaseUnit_nonzero (S:Finset ι) (r:ℕ) (X:Finset ι→ℂ) (h:phaseUnit S r X):phaseNonzero S r X:=by
  intro I hi hc H
  have HH:=h I hi hc
  rw [H,norm_zero] at HH
  norm_num at HH

theorem phase_prod_unit (S:Finset ι) (ζ:ι→ℂ) (hζ:∀ i∈S,‖ζ i‖=1) (I:Finset ι) (hI:I⊆S):
    ‖∏ i∈I,ζ i‖=1:=by rw [norm_prod]; exact Finset.prod_eq_one (fun i hi=>hζ i (hI hi))

theorem phase_slot_factor (S:Finset ι) (r:ℕ) (hr:r+1≤S.card) (X:Finset ι→ℂ) (ζ:ι→ℂ)
    (hx:phaseUnit S (r+1) X) (hζ:∀ i∈S,‖ζ i‖=1)
    (hRatio:∀ i j:ι,i∈S→j∈S→i≠j→∀ A:Finset ι,A⊆(S.erase i).erase j→A.card=r→
      phaseRatio X i j A=ζ i/ζ j):
    ∃ c:ℂ,‖c‖=1 ∧ ∀ I:Finset ι,I⊆S→I.card=r+1→X I=c*(∏ i∈I,ζ i):=by
  classical
  let F:=fun I:Finset ι=>X I/(∏ i∈I,ζ i)
  have hnonzero:=phaseUnit_nonzero S (r+1) X hx
  have hz (i:ι) (hi:i∈S):ζ i≠0:=by
    intro h
    have H:=hζ i hi
    rw [h,norm_zero] at H
    norm_num at H
  have hp (I:Finset ι) (hI:I⊆S):(∏ i∈I,ζ i)≠0:=Finset.prod_ne_zero_iff.mpr (fun i hi=>hz i (hI hi))
  have hstep:∀ A B:Finset ι,A⊆S→B⊆S→A.card=r+1→B.card=r+1→(A∪B).card≤r+2→F A=F B:=by
    intro A B hA hB ha hb hU
    by_cases he:A=B
    · rw [he]
    let C:=A∩B
    have hc:C.card=r:=by
      have H:=Finset.card_union_add_card_inter A B
      have Hlt:C.card<A.card:=by
        have hle:C.card≤A.card:=Finset.card_le_card (show C⊆A from Finset.inter_subset_left)
        apply lt_of_le_of_ne hle
        intro H'
        change C.card=A.card at H'
        have h1:C=A:=Finset.eq_of_subset_of_card_le (show C⊆A from Finset.inter_subset_left) H'.ge
        have h2:C=B:=Finset.eq_of_subset_of_card_le (show C⊆B from Finset.inter_subset_right) (by rw [hb,H',ha])
        exact he (h1.symm.trans h2)
      change (A∪B).card+C.card=A.card+B.card at H
      omega
    have hAB:¬A⊆B:=fun H=>he (Finset.eq_of_subset_of_card_le H (by omega))
    have hBA:¬B⊆A:=fun H=>he (Finset.eq_of_subset_of_card_le H (by omega)).symm
    obtain ⟨i,hiA,hiB⟩:=Finset.not_subset.mp hAB
    obtain ⟨j,hjB,hjA⟩:=Finset.not_subset.mp hBA
    have hiC:i∉C:=fun h=>hiB (Finset.mem_inter.mp h).2
    have hjC:j∉C:=fun h=>hjA (Finset.mem_inter.mp h).1
    have hiS:i∈S:=hA hiA
    have hjS:j∈S:=hB hjB
    have hiJ:i≠j:=fun H=>hiB (H.symm ▸ hjB)
    have hAi:insert i C=A:=by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hiA Finset.inter_subset_left)
      rw [Finset.card_insert_of_notMem hiC,hc,ha]
    have hBj:insert j C=B:=by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hjB Finset.inter_subset_right)
      rw [Finset.card_insert_of_notMem hjC,hc,hb]
    have hCS:C⊆(S.erase i).erase j:=by
      intro k hk
      apply Finset.mem_erase.mpr
      refine ⟨fun H=>hjC (H ▸ hk),Finset.mem_erase.mpr ⟨fun H=>hiC (H ▸ hk),hA (Finset.mem_inter.mp hk).1⟩⟩
    have h:=hRatio i j hiS hjS hiJ C hCS hc
    unfold phaseRatio at h
    rw [hAi,hBj] at h
    have H: X A*ζ j=ζ i*X B:=(div_eq_div_iff (hnonzero B hB hb) (hz j hjS)).mp h
    unfold F
    apply (div_eq_div_iff (hp A hA) (hp B hB)).mpr
    have H1:∏ k∈A,ζ k=ζ i*∏ k∈C,ζ k:=by rw [←hAi,Finset.prod_insert hiC]
    have H2:∏ k∈B,ζ k=ζ j*∏ k∈C,ζ k:=by rw [←hBj,Finset.prod_insert hjC]
    rw [H1,H2,←mul_assoc,H,mul_assoc, mul_comm (X B) _,←mul_assoc,mul_comm (ζ i) _]
    ring
  obtain ⟨I,hI,hIc⟩:=Finset.exists_subset_card_eq hr
  let c:=F I
  have hc:‖c‖=1:=by
    unfold c F
    rw [norm_div,hx I hI hIc,phase_prod_unit S ζ hζ I hI,div_one]
  refine ⟨c,hc,?_⟩
  intro J hJ hJc
  have H:=phase_exchange_connected S (r+1) F hstep J I hJ hI hJc hIc
  change X J/(∏ j∈J,ζ j)=c at H
  exact (div_eq_iff (hp J hJ)).mp H

end YangEvenCuts
