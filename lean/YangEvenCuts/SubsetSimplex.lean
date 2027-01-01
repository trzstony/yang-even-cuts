import YangEvenCuts.SubsetElementary
import YangEvenCuts.InversePairedCompact
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem subsetElem_congr (s:Finset ι) (t u:ι→ℝ) (j:ℕ) (h:∀ i∈s,t i=u i):
    subsetElem s t j=subsetElem s u j:=by
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.prod_congr rfl
  intro i hi
  exact h i ((Finset.mem_powersetCard.mp hI).1 hi)

theorem subsetElem_continuous (s:Finset ι) (j:ℕ):Continuous (fun t:ι→ℝ=>subsetElem s t j):=by
  unfold subsetElem
  apply continuous_finsetSum _
  intro I hI
  exact continuous_finsetProd _ (fun i _=>continuous_apply i)

noncomputable def subsetDeviation (s:Finset ι) (m:ℝ) (t:ι→ℝ):ℝ:=∑ i∈s,(t i-m)^2

theorem subsetDeviation_continuous (s:Finset ι) (m:ℝ):Continuous (subsetDeviation s m):=by
  unfold subsetDeviation
  exact continuous_finsetSum _ (fun i _=>((continuous_apply i).sub continuous_const).pow 2)

def subsetSimplex (s:Finset ι) (m:ℝ):Set (ι→ℝ):=
  {t| (∀ i,0≤t i∧t i≤m) ∧ ∑ i∈s,t i=m}

theorem subsetSimplex_compact (s:Finset ι) (m:ℝ):IsCompact (subsetSimplex s m):=by
  have hc:IsCompact {t:ι→ℝ|∀ i,t i∈Set.Icc (0:ℝ) m}:=isCompact_pi_infinite (fun _=>isCompact_Icc)
  have hd:IsClosed {t:ι→ℝ|∑ i∈s,t i=m}:=isClosed_eq (continuous_finsetSum _ fun i _=>continuous_apply i) continuous_const
  exact hc.inter_right hd

theorem subsetAverage_sum (s:Finset ι) (t:ι→ℝ) (i h:ι) (hi:i∈s) (hh:h∈s) (hne:i≠h):
    ∑ k∈s,subsetAverage t i h k=∑ k∈s,t k:=by
  let R:=(s.erase i).erase h
  have hh':h∈s.erase i:=Finset.mem_erase.mpr ⟨Ne.symm hne,hh⟩
  have hiR:i∉R:=fun he=>Finset.notMem_erase i s (Finset.mem_of_mem_erase he)
  have hhR:h∉R:=Finset.notMem_erase _ _
  have he:s=insert i (insert h R):=by rw [show insert h R=s.erase i from Finset.insert_erase hh',Finset.insert_erase hi]
  have hnot:i∉insert h R:=by simp [hne,hiR]
  have hsum:∑ k∈R,subsetAverage t i h k=∑ k∈R,t k:=by
    apply Finset.sum_congr rfl
    intro k hk
    rw [subsetAverage,ite_eq_right (by intro H; rcases H with rfl|rfl <;> contradiction)]
  rw [he,Finset.sum_insert hnot,Finset.sum_insert hhR,Finset.sum_insert hnot,Finset.sum_insert hhR,hsum]
  simp [subsetAverage]
  ring

theorem subsetAverage_deviation (s:Finset ι) (t:ι→ℝ) (i h:ι) (hi:i∈s) (hh:h∈s) (hne:i≠h) (m:ℝ):
    subsetDeviation s m t-subsetDeviation s m (subsetAverage t i h)=(t i-t h)^2/2:=by
  let R:=(s.erase i).erase h
  have hh':h∈s.erase i:=Finset.mem_erase.mpr ⟨Ne.symm hne,hh⟩
  have hiR:i∉R:=fun he=>Finset.notMem_erase i s (Finset.mem_of_mem_erase he)
  have hhR:h∉R:=Finset.notMem_erase _ _
  have he:s=insert i (insert h R):=by rw [show insert h R=s.erase i from Finset.insert_erase hh',Finset.insert_erase hi]
  have hnot:i∉insert h R:=by simp [hne,hiR]
  have hsum:∑ k∈R,(subsetAverage t i h k-m)^2=∑ k∈R,(t k-m)^2:=by
    apply Finset.sum_congr rfl
    intro k hk
    rw [subsetAverage,ite_eq_right (by intro H; rcases H with rfl|rfl <;> contradiction)]
  unfold subsetDeviation
  rw [he,Finset.sum_insert hnot,Finset.sum_insert hhR,Finset.sum_insert hnot,Finset.sum_insert hhR,hsum]
  simp [subsetAverage]
  ring

theorem subsetAverage_mem (s:Finset ι) (m:ℝ) (t:ι→ℝ) (ht:t∈subsetSimplex s m)
    (i h:ι) (hi:i∈s) (hh:h∈s) (hne:i≠h):subsetAverage t i h∈subsetSimplex s m:=by
  obtain ⟨hbox,hsum⟩:=ht
  constructor
  · intro k
    unfold subsetAverage
    split_ifs
    · constructor <;> linarith [(hbox i).1,(hbox i).2,(hbox h).1,(hbox h).2]
    · exact hbox k
  · rw [subsetAverage_sum s t i h hi hh hne,hsum]

theorem subset_simplex_uniform_max (s:Finset ι) (m:ℝ) (hs:s.Nonempty)
    (t:ι→ℝ) (ht:t∈subsetSimplex s m) (F:(ι→ℝ)→ℝ) (hF:Continuous F)
    (hstep:∀ u∈subsetSimplex s m,∀ i h:ι,i∈s→h∈s→u i≠u h→F u<F (subsetAverage u i h))
    (hcongr:∀ u v, (∀ i∈s,u i=v i)→F u=F v):
    F t≤F (fun _=>m/(s.card:ℝ)):=by
  obtain ⟨u,hu,hmax⟩:=(subsetSimplex_compact s m).exists_isMaxOn ⟨t,ht⟩ hF.continuousOn
  have he:∀ i∈s,∀ h∈s,u i=u h:=by
    intro i hi h hh
    by_contra! hn
    have hne:i≠h:=fun H=>hn (congrArg u H)
    exact (not_lt_of_ge (hmax (subsetAverage_mem s m u hu i h hi hh hne))) (hstep u hu i h hi hh hn)
  obtain ⟨k,hk⟩:=hs
  have hcard:0<(s.card:ℝ):=by exact_mod_cast (Finset.card_pos.mpr ⟨k,hk⟩)
  have hm:∑ i∈s,u i=m:=hu.2
  have huconst:u k=m/(s.card:ℝ):=by
    rw [←hm,(show (∑ i∈s,u i)=∑ i∈s,u k from Finset.sum_congr rfl (fun i hi=>he i hi k hk)),Finset.sum_const,nsmul_eq_mul]
    field_simp
  have hEq:F u=F (fun _=>m/(s.card:ℝ)):=hcongr u _ (fun i hi=>(he i hi k hk).trans huconst)
  rw [←hEq]
  exact hmax ht

end YangEvenCuts
