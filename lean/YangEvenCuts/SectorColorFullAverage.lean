import YangEvenCuts.SectorColorGrouping
import YangEvenCuts.SectorColorUniform
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 800000
variable {n:ℕ}

noncomputable def sectorRetentionNumber (n j k l:ℕ):ℕ:=
  (∑ i∈Finset.range (l+1),(k+l-j).choose i)*2^(n-(j+k+l))

theorem sectorColor_count_uniform (p:SectorTriple n) (s j k l:ℕ)
    (h:sectorTripleDisjoint p) (hc:sectorTripleUnion p=Finset.univ)
    (hy:p.2.1.card=2*s) (h1:(subsetSingles p.1).card=2*j)
    (h2:(subsetSingles p.2.1).card=2*k) (h3:(subsetSingles p.2.2).card=2*l):
    (Finset.univ.filter (fun D:Finset (Fin n)=>sectorColorOK D p∧(sectorColorA D p.2.1).card≤s+j)).card=
      sectorRetentionNumber n j k l:=by
  unfold sectorRetentionNumber sectorColorOK
  have H:=sectorColor_retained_exact p.1 p.2.1 p.2.2 h.1 h.2.1 h.2.2 hc s j k l hy h1 h2 h3
  have he:(Finset.univ:Finset (Fin n)).powerset=(Finset.univ:Finset (Finset (Fin n))):=by ext D; simp
  rw [he] at H
  convert H using 2
  ext D
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

theorem sectorColor_full_average (s j k l:ℕ) (u v w:PlaneFock n)
    (hv:sectorGradeSupport s v) (h1:sectorSinglesDegree j u)
    (h2:sectorSinglesDegree k v) (h3:sectorSinglesDegree l w):
    (∑ D:Finset (Fin n),sectorRetainedVolume D s j u v w)=
      (sectorRetentionNumber n j k l:ℂ)*fullVolume u v w:=by
  classical
  unfold sectorRetainedVolume
  rw [Finset.sum_comm,sector_full_expand,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases H:sectorTripleDisjoint p∧sectorTripleUnion p=Finset.univ
  · rw [if_pos H]
    simp only [H.1,H.2,true_and]
    by_cases hu:u p.1=0
    · simp [sectorTripleTerm,hu]
    by_cases hv':v p.2.1=0
    · simp [sectorTripleTerm,hv']
    by_cases hw:w p.2.2=0
    · simp [sectorTripleTerm,hw]
    have HH:=sectorColor_count_uniform p s j k l H.1 H.2 (hv _ hv') (h1 _ hu) (h2 _ hv') (h3 _ hw)
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,HH]
  · rw [if_neg H,mul_zero]
    apply Finset.sum_eq_zero
    intro D hD
    exact if_neg (fun HH=>H ⟨HH.1,HH.2.1⟩)

end YangEvenCuts
