import YangEvenCuts.SubsetNormalizedPower
import YangEvenCuts.InverseFrameCompact
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
open Set
set_option maxHeartbeats 600000
variable {n:ℕ}

def subsetBestWeights (n r:ℕ):Set (Fin n→ℝ):=
  {t | (∀ i,0≤t i ∧ t i≤1/(2*r:ℝ)) ∧ ∑ i,t i=1}

theorem subsetBestWeights_compact (n r:ℕ):IsCompact (subsetBestWeights n r):=by
  have hc:IsCompact {t:Fin n→ℝ|∀ i,t i∈Set.Icc (0:ℝ) (1/(2*r:ℝ))}:=
    isCompact_pi_infinite (fun _=>isCompact_Icc)
  have hd:IsClosed {t:Fin n→ℝ|∑ i,t i=1}:=isClosed_eq (continuous_finsetSum _ fun i _=>continuous_apply i) continuous_const
  exact hc.inter_right hd

theorem subsetBestWeights_support (r:ℕ) (hr:1≤r) (t:Fin n→ℝ) (ht:t∈subsetBestWeights n r):
    2*r≤(Finset.univ.filter (fun i=>0<t i)).card:=by
  classical
  let S:=Finset.univ.filter (fun i=>0<t i)
  have hs:∑ i∈S,t i=1:=by
    unfold S
    rw [Finset.sum_filter]
    convert ht.2 using 1
    apply Finset.sum_congr rfl; intro i hi
    split_ifs with h
    · rfl
    · linarith [(ht.1 i).1]
  have hb:∑ i∈S,t i≤(S.card:ℝ)*(1/(2*r:ℝ)):=by
    calc
      _ ≤ ∑ i∈S,1/(2*r:ℝ):=Finset.sum_le_sum (fun i hi=>(ht.1 i).2)
      _ = _ := by simp
  rw [hs] at hb
  have hpos:0<(2*r:ℝ):=by positivity
  have hc: (2*r:ℝ)≤(S.card:ℝ):=by
    rw [mul_one_div] at hb
    simpa only [one_mul] using (le_div_iff₀ hpos).mp hb
  exact_mod_cast hc

theorem subsetBestWeights_elem_pos (r:ℕ) (hr:1≤r) (t:Fin n→ℝ) (ht:t∈subsetBestWeights n r):
    0<subsetElem Finset.univ t r:=by
  classical
  let S:=Finset.univ.filter (fun i=>0<t i)
  have hc:r≤S.card:=by have H:2*r≤S.card:=subsetBestWeights_support r hr t ht; omega
  obtain ⟨I,hI,hcard⟩:=Finset.exists_subset_card_eq hc
  have hmem:I∈(Finset.univ:Finset (Fin n)).powersetCard r:=Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcard⟩
  have hprod:0<∏ i∈I,t i:=Finset.prod_pos (fun i hi=>(Finset.mem_filter.mp (hI hi)).2)
  unfold subsetElem
  exact hprod.trans_le (Finset.single_le_sum (fun J hJ=>Finset.prod_nonneg (fun i _=>(ht.1 i).1)) hmem)

end YangEvenCuts
