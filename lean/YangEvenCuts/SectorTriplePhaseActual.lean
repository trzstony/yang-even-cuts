import YangEvenCuts.SectorTripleSum
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {n:ℕ}

noncomputable def sectorPhaseTerms (n r s:ℕ):Finset (Σ K:Finset (Fin n),Finset (Fin n)):=
  ((Finset.univ:Finset (Fin n)).powersetCard (r+s)).sigma (fun K=>K.powersetCard r)

theorem sectorPhaseTerms_card (r s t:ℕ) (hn:n=r+s+t):
    ((sectorPhaseTerms n r s).card:ℝ)=(partitionCount r s t:ℝ):=by
  unfold sectorPhaseTerms
  rw [Finset.card_sigma]
  have H: (∑ K∈(Finset.univ:Finset (Fin n)).powersetCard (r+s),(K.powersetCard r).card)=n.choose (r+s)*(r+s).choose r:=by
    calc
      _=∑ K∈(Finset.univ:Finset (Fin n)).powersetCard (r+s),(r+s).choose r:=by
        apply Finset.sum_congr rfl; intro K hK
        rw [Finset.card_powersetCard,(Finset.mem_powersetCard.mp hK).2]
      _=_:=by simp
  rw [H,Nat.cast_mul,choose_real_factorial (by omega:r+s≤n),choose_real_factorial (by omega:r≤r+s),
    partitionCount_factorial,show n-(r+s)=t by omega,show r+s-r=s by omega,hn]
  field_simp

theorem sectorPhaseTerms_nonempty (r s t:ℕ) (hn:n=r+s+t):(sectorPhaseTerms n r s).Nonempty:=by
  unfold sectorPhaseTerms
  obtain ⟨K,hK⟩:=Finset.powersetCard_nonempty.mpr (by simp; omega:r+s≤(Finset.univ:Finset (Fin n)).card)
  obtain ⟨I,hI⟩:=Finset.powersetCard_nonempty.mpr (by rw [(Finset.mem_powersetCard.mp hK).2]; omega:r≤K.card)
  exact ⟨⟨K,I⟩,Finset.mem_sigma.mpr ⟨hK,hI⟩⟩

noncomputable def sectorPhaseCoeff (r:ℕ) (x:PlaneFock n) (I:Finset (Fin n)):ℂ:=
  (Real.sqrt (n.choose r:ℝ):ℂ)*x (pairCoords I)

theorem sectorPhaseCoeff_unit (r:ℕ) (hr:r≤n) (x:PlaneFock n)
    (hx:∀ I:Finset (Fin n),I.card=r→‖x (pairCoords I)‖^2=1/(n.choose r:ℝ)):
    phaseUnit Finset.univ r (sectorPhaseCoeff r x):=by
  intro I hI hc
  unfold sectorPhaseCoeff
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hn:0<(n.choose r:ℝ):=by exact_mod_cast Nat.choose_pos hr
  have H:(Real.sqrt (n.choose r:ℝ)*‖x (pairCoords I)‖)^2=1:=by rw [mul_pow,Real.sq_sqrt hn.le,hx I hc]; field_simp
  exact (sq_eq_sq₀ (by positivity) (by norm_num)).mp (by simpa using H)

theorem sectorTriple_phase_partition (r s t:ℕ) (hn:n=r+s+t)
    (x y z:PlaneFock n) (hpx:sectorPairedSupport r x) (hpy:sectorPairedSupport s y)
    (hX:phaseUnit Finset.univ r (sectorPhaseCoeff r x))
    (hY:phaseUnit Finset.univ s (sectorPhaseCoeff s y))
    (hZ:phaseUnit Finset.univ t (sectorPhaseCoeff t z))
    (hvol:‖fullVolume x y z‖^2=yang r s t):
    ∃ c:ℂ,phasePartition Finset.univ r s t (sectorPhaseCoeff r x) (sectorPhaseCoeff s y) (sectorPhaseCoeff t z) c:=by
  classical
  let f:=fun p:Σ K:Finset (Fin n),Finset (Fin n)=>sectorPhaseCoeff r x p.2*sectorPhaseCoeff s y (p.1\p.2)*sectorPhaseCoeff t z (Finset.univ\p.1)
  let M:=sectorPhaseTerms n r s
  have hf:∀ p∈M,‖f p‖=1:=by
    intro p hp
    obtain ⟨hp1,hp2⟩:=Finset.mem_sigma.mp hp
    obtain ⟨hsub,hc⟩:=Finset.mem_powersetCard.mp hp2
    have hK: p.1.card=r+s:=(Finset.mem_powersetCard.mp hp1).2
    have hJ:(p.1\p.2).card=s:=by rw [Finset.card_sdiff_of_subset hsub,hK,hc]; omega
    have h3:((Finset.univ:Finset (Fin n))\p.1).card=t:=by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hK]; omega
    unfold f
    rw [norm_mul,norm_mul,hX _ (Finset.subset_univ _) hc,hY _ (Finset.subset_univ _) hJ,hZ _ (Finset.subset_univ _) h3,one_mul,one_mul]
  let a:=Real.sqrt (n.choose r:ℝ)
  let b:=Real.sqrt (n.choose s:ℝ)
  let d:=Real.sqrt (n.choose t:ℝ)
  have ha:0<a:=Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega:r≤n))
  have hb:0<b:=Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega:s≤n))
  have hd:0<d:=Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega:t≤n))
  have hsum:∑ p∈M,f p=((a*b*d:ℝ):ℂ)*fullVolume x y z:=by
    unfold M sectorPhaseTerms
    rw [Finset.sum_sigma,sectorTriple_sum r s x y z hpx hpy,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro K hK
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    unfold f sectorPhaseCoeff a b d
    push_cast
    ring
  have hcount:‖∑ p∈M,f p‖=(M.card:ℝ):=by
    rw [hsum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity:a*b*d>0),sectorPhaseTerms_card r s t hn]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,hvol,mul_pow,mul_pow,show a^2=(n.choose r:ℝ) from Real.sq_sqrt (by positivity),show b^2=(n.choose s:ℝ) from Real.sq_sqrt (by positivity),show d^2=(n.choose t:ℝ) from Real.sq_sqrt (by positivity)]
    rw [hn,←flat_count_constant]
    have hr0:((r+s+t).choose r:ℝ)≠0:=by exact_mod_cast Nat.choose_ne_zero (by omega:r≤r+s+t)
    have hs0:((r+s+t).choose s:ℝ)≠0:=by exact_mod_cast Nat.choose_ne_zero (by omega:s≤r+s+t)
    have ht0:((r+s+t).choose t:ℝ)≠0:=by exact_mod_cast Nat.choose_ne_zero (by omega:t≤r+s+t)
    field_simp
  obtain ⟨c,hc,hconst⟩:=phase_sum_unit_equal M f (sectorPhaseTerms_nonempty r s t hn) hf hcount
  refine ⟨c,?_⟩
  intro I J K hi hj hk hd1 hd2 hu
  let p:Σ L:Finset (Fin n),Finset (Fin n):=⟨I∪J,I⟩
  have hp:p∈M:=Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by rw [Finset.card_union_of_disjoint hd1,hi,hj]⟩,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left,hi⟩⟩
  have H:=hconst p hp
  change sectorPhaseCoeff r x I*sectorPhaseCoeff s y ((I∪J)\I)*sectorPhaseCoeff t z (Finset.univ\(I∪J))=c at H
  have hJ':(I∪J)\I=J:=by
    ext j
    simp only [Finset.mem_sdiff,Finset.mem_union]
    have h:¬(j∈I∧j∈J):=fun H=>Finset.disjoint_left.mp hd1 H.1 H.2
    tauto
  have hK':Finset.univ\(I∪J)=K:=by
    ext k
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
    have H:k∈I∪J∨k∈K:=by rw [←Finset.mem_union,hu]; exact Finset.mem_univ _
    have H':¬(k∈I∪J∧k∈K):=fun H=>Finset.disjoint_left.mp hd2 H.1 H.2
    tauto
  rwa [hJ',hK'] at H

end YangEvenCuts
