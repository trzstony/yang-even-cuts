import YangEvenCuts.SectorColorSignErase
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 800000
variable {n:ℕ}
abbrev SectorCoord (n:ℕ):=Finset (Fin (2*n))
abbrev SectorTriple (n:ℕ):=SectorCoord n × SectorCoord n × SectorCoord n

def sectorTripleDisjoint (p:SectorTriple n):Prop:=
  Disjoint p.1 p.2.1∧Disjoint p.1 p.2.2∧Disjoint p.2.1 p.2.2
instance (p:SectorTriple n):Decidable (sectorTripleDisjoint p):=by unfold sectorTripleDisjoint; infer_instance

noncomputable def sectorTripleSign (p:SectorTriple n):ℂ:=
  shuffleSign p.1 p.2.1*shuffleSign (p.1∪p.2.1) p.2.2

def sectorTripleUnion (p:SectorTriple n):SectorCoord n:=p.1∪p.2.1∪p.2.2

noncomputable def sectorTripleTerm (u v w:PlaneFock n) (p:SectorTriple n):ℂ:=
  sectorTripleSign p*u p.1*v p.2.1*w p.2.2

theorem sector_basis_triple (X Y Z S:SectorCoord n):
    wedgeFock (wedgeFock (fockDelta X) (fockDelta Y)) (fockDelta Z) S=
      if sectorTripleDisjoint (X,Y,Z)∧sectorTripleUnion (X,Y,Z)=S
      then sectorTripleSign (X,Y,Z) else 0:=by
  classical
  rw [wedgeFock_delta_delta]
  by_cases h:Disjoint X Y
  · rw [if_pos h,wedgeFock_smul_left,wedgeFock_delta_delta]
    by_cases h':Disjoint (X∪Y) Z
    · have H:=Finset.disjoint_union_left.mp h'
      rw [if_pos h',PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,fockDelta_apply]
      by_cases Hs:X∪Y∪Z=S
      · have HH:sectorTripleDisjoint (X,Y,Z)∧sectorTripleUnion (X,Y,Z)=S:=⟨⟨h,H.1,H.2⟩,Hs⟩
        rw [if_pos HH,if_pos Hs.symm,mul_one]
        rfl
      · have HH:¬(sectorTripleDisjoint (X,Y,Z)∧sectorTripleUnion (X,Y,Z)=S):=fun H=>Hs H.2
        rw [if_neg HH,if_neg (Ne.symm Hs),mul_zero,mul_zero]
    · rw [if_neg h',smul_zero,PiLp.zero_apply,if_neg]
      exact fun H=>h' (Finset.disjoint_union_left.mpr ⟨H.1.2.1,H.1.2.2⟩)
  · rw [if_neg h,wedgeFock_zero_left,PiLp.zero_apply,if_neg]
    exact fun H=>h H.1.1

theorem sector_triple_expand (u v w:PlaneFock n) (S:SectorCoord n):
    wedgeFock (wedgeFock u v) w S=
    ∑ p:SectorTriple n,if sectorTripleDisjoint p∧sectorTripleUnion p=S then sectorTripleTerm u v w p else 0:=by
  classical
  let F:=fun X Y Z:SectorCoord n=>if sectorTripleDisjoint (X,Y,Z)∧sectorTripleUnion (X,Y,Z)=S then sectorTripleTerm u v w (X,Y,Z) else 0
  have H: wedgeFock (wedgeFock u v) w S=∑ Z,∑ Y,∑ X,F X Y Z:=by
    conv_lhs => rw [←fockDelta_span u,←fockDelta_span v,←fockDelta_span w]
    simp only [wedgeFock_sum_left,wedgeFock_sum_right,wedgeFock_smul_left,wedgeFock_smul_right,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Z hZ
    apply Finset.sum_congr rfl
    intro Y hY
    apply Finset.sum_congr rfl
    intro X hX
    rw [sector_basis_triple]
    unfold F
    by_cases H:sectorTripleDisjoint (X,Y,Z)∧sectorTripleUnion (X,Y,Z)=S
    · rw [if_pos H,if_pos H]
      unfold sectorTripleTerm
      ring
    · rw [if_neg H,if_neg H]
      ring
  rw [H]
  change (∑ Z,∑ Y,∑ X,F X Y Z)=∑ p:SectorTriple n,F p.1 p.2.1 p.2.2
  simp only [Fintype.sum_prod_type]
  calc
    _=∑ Z,∑ X,∑ Y,F X Y Z:=by
      apply Finset.sum_congr rfl
      intro Z hZ
      exact Finset.sum_comm
    _=∑ X,∑ Z,∑ Y,F X Y Z:=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl
      intro X hX
      exact Finset.sum_comm

theorem sector_full_expand (u v w:PlaneFock n):
    fullVolume u v w=
    ∑ p:SectorTriple n,if sectorTripleDisjoint p∧sectorTripleUnion p=Finset.univ then sectorTripleTerm u v w p else 0:=
  sector_triple_expand u v w Finset.univ

theorem sector_pure_expand (u v w:PlaneFock n):
    sectorPureVolume u v w=
    ∑ p:SectorTriple n, if sectorTripleDisjoint p then
      (sectorExp (n:=n) 1 (Finset.univ\sectorTripleUnion p))*sectorTripleTerm u v w p else 0:=by
  classical
  unfold sectorPureVolume
  rw [←wedgeFock_assoc u v w,sector_wedgeFock_powerset]
  simp only [sector_triple_expand,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h:sectorTripleDisjoint p
  · simp only [h,true_and,if_true]
    rw [Finset.sum_eq_single (Finset.univ\sectorTripleUnion p)]
    · have HH:Finset.univ\(Finset.univ\sectorTripleUnion p)=sectorTripleUnion p:=by ext i; simp
      rw [HH,if_pos rfl]
      have hS:shuffleSign (Finset.univ\sectorTripleUnion p) (sectorTripleUnion p)*
          sectorExp (n:=n) 1 (Finset.univ\sectorTripleUnion p)=sectorExp 1 (Finset.univ\sectorTripleUnion p):=by
        by_cases hE:∃ I:Finset (Fin n),pairCoords I=Finset.univ\sectorTripleUnion p
        · obtain ⟨I,hI⟩:=hE
          have hd:Disjoint (pairCoords I) (sectorTripleUnion p):=by rw [hI]; exact Finset.disjoint_sdiff.symm
          rw [←hI,inversePlaneSign _ _ hd,one_mul]
        · rw [sectorExp_zero 1 _ (by simpa only [not_exists] using hE),mul_zero]
      rw [hS]
    · intro U hU H
      have H':Finset.univ\U≠sectorTripleUnion p:=by
        intro he
        apply H
        ext i
        have hh:Finset.univ\(Finset.univ\U)=U:=by ext j; simp
        rw [←he,hh]
      rw [if_neg (Ne.symm H'),mul_zero]
    · simp
  · simp [h]
end YangEvenCuts
