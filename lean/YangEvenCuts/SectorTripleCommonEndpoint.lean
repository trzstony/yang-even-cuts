import YangEvenCuts.SectorPhasePower
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {n:ℕ}

theorem sectorPhaseCoeff_to_power (r:ℕ) (hr:r≤n) (x:PlaneFock n) (hx:sectorPairedSupport r x)
    (ζ:Fin n→ℂ) (hζ:∀ i,‖ζ i‖=1) (a:ℂ)
    (hphase:∀ I:Finset (Fin n),I⊆Finset.univ→I.card=r→sectorPhaseCoeff r x I=a*(∏ i∈I,ζ i)):
    x=a • gradeEmbed (Q (flatTwoForm (sectorPhaseFrame ζ hζ)) r):=by
  have hn:0<(n.choose r:ℝ):=by exact_mod_cast Nat.choose_pos hr
  have hsc:(Real.sqrt (n.choose r:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr hn).ne'
  rw [sectorPhaseFrame_Q ζ hζ r hr]
  ext U
  by_cases h:∃ I:Finset (Fin n),I.card=r∧U=pairCoords I
  · obtain ⟨I,hI,rfl⟩:=h
    rw [PiLp.smul_apply,gradeEmbed_at,dite_eq_left (by rw [pairCoords_card,hI])]
    change x (pairCoords I)=a*embedPaired (((Real.sqrt (n.choose r:ℝ):ℂ)⁻¹) • sectorPhaseMonomial ζ r) (pairIndex (⟨I,hI⟩:DetIndex n r))
    rw [embedPaired_at]
    have H:=hphase I (Finset.subset_univ _) hI
    unfold sectorPhaseCoeff at H
    simp only [Pi.smul_apply,smul_eq_mul,sectorPhaseMonomial]
    apply mul_left_cancel₀ hsc
    rw [H]
    field_simp
    <;> ring
  · have hz:x U=0:=by by_contra hh; exact h (hx U hh)
    rw [hz,PiLp.smul_apply,gradeEmbed_at]
    split_ifs with hU
    · have H:∀ I:DetIndex n r,pairIndex I≠(⟨U,hU⟩:DetIndex (2*n) (2*r)):=by
        intro I hh
        exact h ⟨I.val,I.property,(congrArg Subtype.val hh).symm⟩
      rw [embedPaired_zero _ _ H,smul_zero]
    · rw [smul_zero]

theorem sector_triple_common (r s t:ℕ) (hn:n=r+s+t) (hr:0<r) (hs:0<s) (ht:0<t)
    (x y z:PlaneFock n) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (hpx:sectorPairedSupport r x) (hgy:sectorGradeSupport s y) (hgz:sectorGradeSupport t z)
    (hvol:‖fullVolume x y z‖^2=yang r s t):
    ∃ (e:Frame (2*n)) (a b d:ℂ),‖a‖=1∧‖b‖=1∧‖d‖=1 ∧
      x=a • gradeEmbed (Q (flatTwoForm e) r) ∧
      y=b • gradeEmbed (Q (flatTwoForm e) s) ∧
      z=d • gradeEmbed (Q (flatTwoForm e) t):=by
  obtain ⟨hpy,hpz,hxy,hxz,hyz⟩:=sector_triple_paired r s t hn hr hs x y z hx hy hz hpx hgy hgz hvol
  obtain ⟨hX,hY,hZ⟩:=sectorTriple_uniform r s t hn hr hs ht x y z hx hy hz hpx hpy hpz hxy hxz
  have hX':=sectorPhaseCoeff_unit r (by omega) x hX
  have hY':=sectorPhaseCoeff_unit s (by omega) y hY
  have hZ':=sectorPhaseCoeff_unit t (by omega) z hZ
  obtain ⟨c,hpart⟩:=sectorTriple_phase_partition r s t hn x y z hpx hpy hX' hY' hZ' hvol
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨ζ,hζ,a,b,d,ha,hb,hd,hXa,hYb,hZd⟩:=phase_common_factor (Finset.univ:Finset (Fin n)) i j k
    (by simpa using hn) (sectorPhaseCoeff (i+1) x) (sectorPhaseCoeff (j+1) y) (sectorPhaseCoeff (k+1) z) c hpart hX' hY' hZ'
  let e:=sectorPhaseFrame ζ (fun p=>hζ p (Finset.mem_univ p))
  refine ⟨e,a,b,d,ha,hb,hd,?_,?_,?_⟩
  · exact sectorPhaseCoeff_to_power (i+1) (by omega) x hpx ζ (fun p=>hζ p (Finset.mem_univ p)) a hXa
  · exact sectorPhaseCoeff_to_power (j+1) (by omega) y hpy ζ (fun p=>hζ p (Finset.mem_univ p)) b hYb
  · exact sectorPhaseCoeff_to_power (k+1) (by omega) z hpz ζ (fun p=>hζ p (Finset.mem_univ p)) d hZd

end YangEvenCuts
