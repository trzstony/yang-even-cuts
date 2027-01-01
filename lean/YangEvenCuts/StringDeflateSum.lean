import YangEvenCuts.StringDeflateLocalWeight
import YangEvenCuts.SectorPairedGeneral
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n:ℕ}

theorem stringDeflate_mask_sum (z:Fin n→ℝ) (p k:ℕ) (x:PlaneFock n)
    (hx:sectorGradeSupport (p+1) x) (hs:sectorSinglesDegree 1 x)
    (htan:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm z) p) (gradeEmbed u)) x=0)
    (t:Fin n→ℝ) (hz:z=(fun i=>Real.sqrt (t i)))
    (C:ℝ) (hC:0≤C)
    (H:∀ M:Finset (Fin (2*n)),(∀ j∈M,subsetMate j∉M)→M.card=2→
      (∀ S,subsetSector M x S≠0→subsetSingles S=M∧S.card=M.card+2*p)→
      (∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm z) p) (gradeEmbed u)) (subsetSector M x)=0)→
      ‖wedgeFock (subsetQ t k) (subsetSector M x)‖^2≤C*‖subsetSector M x‖^2):
    ‖wedgeFock (subsetQ t k) x‖^2≤C*‖x‖^2:=by
  classical
  rw [sectorNorm_partition (wedgeFock (subsetQ t k) x),sectorNorm_partition x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro M hM
  have hp:∀ U,subsetQ t k U≠0→∃ I:Finset (Fin n),U=pairCoords I:=by
    intro U H
    obtain ⟨I,_,hI⟩:=stringLocalQ_paired_support (fun i=>Real.sqrt (t i)) k U H
    exact ⟨I,hI⟩
  rw [subsetWedge_sector M _ _ hp]
  by_cases H0:subsetSector M x=0
  · rw [H0,wedgeFock_zero_right,norm_zero]
    norm_num
  have HM:∃ U,subsetSector M x U≠0:=by
    by_contra! HH
    apply H0
    ext U
    exact HH U
  obtain ⟨U,hU⟩:=HM
  obtain ⟨hUM,hxU⟩:=sectorNorm_mask_support M x U hU
  have hMval:∀ j∈M,subsetMate j∉M:=by rw [←hUM]; exact sectorSingle_valid _
  have hM2:M.card=2:=by rw [←hUM]; simpa using hs U hxU
  have hxs:∀ S,subsetSector M x S≠0→subsetSingles S=M∧S.card=M.card+2*p:=by
    intro S H
    obtain ⟨h1,h2⟩:=sectorNorm_mask_support M x S H
    refine ⟨h1,?_⟩
    rw [hx S h2,hM2]
    omega
  have hts:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm z) p) (gradeEmbed u)) (subsetSector M x)=0:=by
    rw [hz] at htan ⊢
    exact subsetTangent_sector t p x htan M
  exact H M hMval hM2 hxs hts

end YangEvenCuts
