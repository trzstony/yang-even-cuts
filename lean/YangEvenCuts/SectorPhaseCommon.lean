import YangEvenCuts.SectorPhaseFactor
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
variable {ι:Type*} [DecidableEq ι]

theorem phase_common_factor (S:Finset ι) (r s t:ℕ)
    (hcard:S.card=(r+1)+(s+1)+(t+1)) (X Y Z:Finset ι→ℂ) (c:ℂ)
    (hpart:phasePartition S (r+1) (s+1) (t+1) X Y Z c)
    (hx:phaseUnit S (r+1) X) (hy:phaseUnit S (s+1) Y) (hz:phaseUnit S (t+1) Z):
    ∃ ζ:ι→ℂ, (∀ i∈S,‖ζ i‖=1) ∧
      ∃ a b d:ℂ,‖a‖=1∧‖b‖=1∧‖d‖=1∧
        (∀ I:Finset ι,I⊆S→I.card=r+1→X I=a*(∏ i∈I,ζ i)) ∧
        (∀ I:Finset ι,I⊆S→I.card=s+1→Y I=b*(∏ i∈I,ζ i)) ∧
        (∀ I:Finset ι,I⊆S→I.card=t+1→Z I=d*(∏ i∈I,ζ i)):=by
  classical
  have hx0:=phaseUnit_nonzero S (r+1) X hx
  have hy0:=phaseUnit_nonzero S (s+1) Y hy
  have hz0:=phaseUnit_nonzero S (t+1) Z hz
  have hex (i j:ι) (hi:i∈S) (hj:j∈S) (hne:i≠j):
      ∃ A:Finset ι,A⊆(S.erase i).erase j ∧ A.card=r:=by
    have hj':j∈S.erase i:=Finset.mem_erase.mpr ⟨hne.symm,hj⟩
    have H:((S.erase i).erase j).card=r+s+t+1:=by rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi]; omega
    exact Finset.exists_subset_card_eq (by omega)
  let ρ:ι→ι→ℂ:=fun i j=>if h:i∈S∧j∈S∧i≠j then
      phaseRatio X i j (Classical.choose (hex i j h.1 h.2.1 h.2.2)) else 1
  have hρdiag (i:ι):ρ i i=1:=by simp [ρ]
  have hρ (i j:ι) (hi:i∈S) (hj:j∈S) (hne:i≠j) (A:Finset ι)
      (hA:A⊆(S.erase i).erase j) (ha:A.card=r):ρ i j=phaseRatio X i j A:=by
    unfold ρ
    rw [dif_pos ⟨hi,hj,hne⟩]
    let B:=Classical.choose (hex i j hi hj hne)
    have hB:=Classical.choose_spec (hex i j hi hj hne)
    exact phase_ratio_independent S r s (t+1) i j hi hj hne X Y Z c hcard (by omega) hpart hx0 hy0 hz0 B A hB.1 hA hB.2 ha
  have hρunit (i j:ι) (hi:i∈S) (hj:j∈S):‖ρ i j‖=1:=by
    by_cases h:i=j
    · subst j; rw [hρdiag,norm_one]
    obtain ⟨A,hA,ha⟩:=hex i j hi hj h
    rw [hρ i j hi hj h A hA ha,phaseRatio,norm_div]
    have hAi:i∉A:=fun H=>Finset.notMem_erase i S (Finset.mem_of_mem_erase (hA H))
    have hAj:j∉A:=fun H=>Finset.notMem_erase j (S.erase i) (hA H)
    have hAS:A⊆S:=fun k hk=>Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hA hk))
    rw [hx _ (Finset.insert_subset hi hAS) (by rw [Finset.card_insert_of_notMem hAi,ha]),
        hx _ (Finset.insert_subset hj hAS) (by rw [Finset.card_insert_of_notMem hAj,ha]),div_one]
  have hρsym (i j:ι) (hi:i∈S) (hj:j∈S):ρ i j*ρ j i=1:=by
    by_cases h:i=j
    · subst j; rw [hρdiag,one_mul]
    obtain ⟨A,hA,ha⟩:=hex i j hi hj h
    have hA':A⊆(S.erase j).erase i:=by
      intro u hu
      have H:=hA hu
      simp only [Finset.mem_erase] at H ⊢
      tauto
    rw [hρ i j hi hj h A hA ha,hρ j i hj hi (Ne.symm h) A hA' ha,phaseRatio,phaseRatio]
    have hAi:i∉A:=fun H=>Finset.notMem_erase i S (Finset.mem_of_mem_erase (hA H))
    have hAj:j∉A:=fun H=>Finset.notMem_erase j (S.erase i) (hA H)
    have hAS:A⊆S:=fun k hk=>Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hA hk))
    have hI:=hx0 _ (Finset.insert_subset hi hAS) (by rw [Finset.card_insert_of_notMem hAi,ha])
    have hJ:=hx0 _ (Finset.insert_subset hj hAS) (by rw [Finset.card_insert_of_notMem hAj,ha])
    field_simp
  have hcocycle (i j k:ι) (hi:i∈S) (hj:j∈S) (hk:k∈S):ρ i j*ρ j k=ρ i k:=by
    by_cases hij:i=j
    · subst j; rw [hρdiag,one_mul]
    by_cases hjk:j=k
    · subst k; rw [hρdiag,mul_one]
    by_cases hik:i=k
    · subst k; rw [hρsym i j hi hj,hρdiag]
    let U:=((S.erase i).erase j).erase k
    have hj':j∈S.erase i:=Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩
    have hk':k∈(S.erase i).erase j:=Finset.mem_erase.mpr ⟨Ne.symm hjk,Finset.mem_erase.mpr ⟨Ne.symm hik,hk⟩⟩
    have hu:U.card=r+s+t:=by unfold U; rw [Finset.card_erase_of_mem hk',Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi]; omega
    obtain ⟨A,hA,ha⟩:=Finset.exists_subset_card_eq (show r≤U.card by omega)
    have hAij:A⊆(S.erase i).erase j:=hA.trans (Finset.erase_subset _ _)
    have hAik:A⊆(S.erase i).erase k:=by
      intro u hu
      have h:=Finset.mem_erase.mp (hA hu)
      exact Finset.mem_erase.mpr ⟨h.1,Finset.mem_of_mem_erase h.2⟩
    have hAjk:A⊆(S.erase j).erase k:=by
      intro u hu
      have h:=Finset.mem_erase.mp (hA hu)
      have h':=Finset.mem_erase.mp h.2
      exact Finset.mem_erase.mpr ⟨h.1,Finset.mem_erase.mpr ⟨h'.1,Finset.mem_of_mem_erase h'.2⟩⟩
    rw [hρ i j hi hj hij A hAij ha,hρ j k hj hk hjk A hAjk ha,hρ i k hi hk hik A hAik ha]
    unfold phaseRatio
    have hAj:j∉A:=fun H=>Finset.notMem_erase j (S.erase i) (hAij H)
    have hAS:A⊆S:=fun u hu=>Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hAij hu))
    have hJ:=hx0 _ (Finset.insert_subset hj hAS) (by rw [Finset.card_insert_of_notMem hAj,ha])
    field_simp
  obtain ⟨p,hp⟩:=Finset.card_pos.mp (by omega:0<S.card)
  let ζ:=fun i=>ρ i p
  have hζ:∀ i∈S,‖ζ i‖=1:=fun i hi=>hρunit i p hi hp
  have hR (i j:ι) (hi:i∈S) (hj:j∈S):ρ i j=ζ i/ζ j:=by
    apply (eq_div_iff (norm_pos_iff.mp (by rw [hζ j hj]; norm_num))).2
    exact hcocycle i j p hi hj hp
  have hRatioX:∀ i j:ι,i∈S→j∈S→i≠j→∀ A:Finset ι,A⊆(S.erase i).erase j→A.card=r→phaseRatio X i j A=ζ i/ζ j:=by
    intro i j hi hj hne A hA ha
    rw [←hρ i j hi hj hne A hA ha,hR i j hi hj]
  have hRatioY:∀ i j:ι,i∈S→j∈S→i≠j→∀ B:Finset ι,B⊆(S.erase i).erase j→B.card=s→phaseRatio Y i j B=ζ i/ζ j:=by
    intro i j hi hj hne B hB hb
    obtain ⟨A,hA,ha⟩:=hex i j hi hj hne
    exact (phase_ratio_cross S r s (t+1) i j hi hj hne X Y Z c hcard (by omega) hpart hx0 hy0 hz0 A B hA hB ha hb).symm.trans (hRatioX i j hi hj hne A hA ha)
  have hpart' := phasePartition_swap23 S (r+1) (s+1) (t+1) X Y Z c hpart
  have hRatioZ:∀ i j:ι,i∈S→j∈S→i≠j→∀ B:Finset ι,B⊆(S.erase i).erase j→B.card=t→phaseRatio Z i j B=ζ i/ζ j:=by
    intro i j hi hj hne B hB hb
    obtain ⟨A,hA,ha⟩:=hex i j hi hj hne
    exact (phase_ratio_cross S r t (s+1) i j hi hj hne X Z Y c (by omega) (by omega) hpart' hx0 hz0 hy0 A B hA hB ha hb).symm.trans (hRatioX i j hi hj hne A hA ha)
  obtain ⟨a,ha,hA⟩:=phase_slot_factor S r (by omega) X ζ hx hζ hRatioX
  obtain ⟨b,hb,hB⟩:=phase_slot_factor S s (by omega) Y ζ hy hζ hRatioY
  obtain ⟨d,hd,hD⟩:=phase_slot_factor S t (by omega) Z ζ hz hζ hRatioZ
  exact ⟨ζ,hζ,a,b,d,ha,hb,hd,hA,hB,hD⟩

end YangEvenCuts
