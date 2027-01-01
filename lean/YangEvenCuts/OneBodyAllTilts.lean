import YangEvenCuts.OneBodyInterior
import YangEvenCuts.OneBodyClipInterior

namespace YangEvenCuts
open scoped BigOperators Topology
open Filter

theorem oneBodyClip_valid (γ w₀ θ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hw₀:0<w₀)
    (hz0:0<oneBodyZ γ w₀ 0) (hzγ:oneBodyZ γ w₀ 0<γ) :
    0≤oneBodyZ γ w₀ (oneBodyClip γ w₀ θ) ∧
      oneBodyZ γ w₀ (oneBodyClip γ w₀ θ)≤γ ∧
      oneBodyZ γ w₀ (oneBodyClip γ w₀ θ)<1 := by
  have hU:=oneBodyUpper_pos γ w₀ hw₀ hz0 hγ
  apply oneBody_valid_range γ w₀ _ hγ hγ1 hw₀
  · unfold oneBodyClip
    split_ifs with hlt
    · exact max_le ((oneBodyLower_neg γ w₀ hw₀ hzγ hγ hlt).le.trans hU.le) (min_le_right _ _)
    · exact min_le_right _ _
  · intro hlt
    unfold oneBodyClip
    rw [if_pos hlt]
    exact le_max_left _ _

section
variable {r s t:ℕ}
local notation "d" => 2*(r+s+t)

theorem oneBody_all_maximizer (hr:0<r) (hs:0<s) (ht:0<t) (hst:s≤t)
    (x:HilbertForm d (2*r)) (y:HilbertForm d (2*s)) (z:HilbertForm d (2*t))
    (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t))
    (θ:Fin d→ℝ) :
    let a:=slotFraction (r+s+t) r
    let b:=slotFraction (r+s+t) s
    let c:=slotFraction (r+s+t) t
    let γ:=oneBodyGamma b c
    tiltNormSq θ x≤weightedEnvelope r s t/maximalVolumeSq d (2*r) (2*s) (2*t)*
      Real.exp (2*a*(∑ i:Fin d,θ i)+16/γ^2*(∑ i:Fin d,(θ i)^2)) := by
  let n:=r+s+t
  let a:=slotFraction n r
  let b:=slotFraction n s
  let c:=slotFraction n t
  let γ:=oneBodyGamma b c
  let A₀:=weightedA (fractionU a b c) (fractionU₂ a b c)
  let w₀:=A₀^4
  let C:=fun i:Fin d=>oneBodyClip γ w₀ (θ i)
  let F:=maximalVolumeSq d (2*r) (2*s) (2*t)
  let W:=weightedEnvelope r s t
  have hn:0<n:=by unfold n; omega
  have ha:=slotFraction_pos n r hr hn
  have hb:=slotFraction_pos n s hs hn
  have hc:=slotFraction_pos n t ht hn
  have habc:a+b+c=1:=slotFraction_sum r s t hn
  have hbc:b≤c:=by unfold b c slotFraction; gcongr
  have hγ:=oneBodyGamma_pos_le_one a b c ha hb hc habc hbc
  have hbase:=oneBody_baseline a b c ha hb hc habc
  have hA:0<A₀:=hbase.1
  have hw:0<w₀:=pow_pos hA _
  have hz0:0<oneBodyZ γ w₀ 0:=hbase.2.2.2.1
  have hzγ:oneBodyZ γ w₀ 0<γ:=hbase.2.2.2.2.1
  have hSlope:oneBodyLprime γ w₀ 0=2*a:=hbase.2.2.2.2.2.1
  let η:=fun lam:ℝ=>fun i:Fin d=>lam*C i
  have hη:Continuous η:=by dsimp [η]; fun_prop
  have hη1:η 1=C:=by funext i; simp [η]
  have hlim: Tendsto η (𝓝[Set.Ioo (0:ℝ) 1] 1) (𝓝 C):=by
    rw [← hη1]
    exact hη.continuousAt.continuousWithinAt
  letI : NeBot (𝓝[Set.Ioo (0:ℝ) 1] 1):=right_nhdsWithin_Ioo_neBot (by norm_num)
  have hsumlim:Tendsto (fun lam:ℝ=>∑ i:Fin d,oneBodyL γ w₀ (η lam i))
      (𝓝[Set.Ioo (0:ℝ) 1] 1) (𝓝 (∑ i:Fin d,oneBodyL γ w₀ (C i))) := by
    apply tendsto_finsetSum
    intro i _
    have hv:=oneBodyClip_valid γ w₀ (θ i) hγ.1 hγ.2 hw hz0 hzγ
    have habs:|oneBodyZ γ w₀ (C i)|<1:=by rw [abs_of_nonneg hv.1]; exact hv.2.2
    exact (oneBodyL_deriv γ w₀ (C i) hγ.1.ne' hw habs).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp hlim)
  have hclip:tiltNormSq C x≤W/F*Real.exp ((∑ i:Fin d,oneBodyL γ w₀ (C i))-(d:ℝ)*oneBodyL γ w₀ 0):=by
    apply le_of_tendsto_of_tendsto ((tiltNormSq_continuous x).continuousAt.tendsto.comp hlim)
      ((Real.continuous_exp.continuousAt.tendsto.comp (hsumlim.sub_const _)).const_mul (W/F))
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact oneBody_interior_raw hr hs ht hst x y z hx hy hz he (η lam)
      (fun i=>oneBodyClip_interior γ w₀ (θ i) lam hγ.1 hγ.2 hw hz0 hzγ hlam.1 hlam.2)
  have hcomp:=tiltNormSq_compare θ C x
  have hmt:tiltNormSq θ x≤W/F*Real.exp ((∑ i:Fin d,oneBodyExtendedL γ w₀ (θ i))-(d:ℝ)*oneBodyL γ w₀ 0) := by
    apply hcomp.trans ((mul_le_mul_of_nonneg_left hclip (Real.exp_pos _).le).trans_eq _)
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    unfold oneBodyExtendedL
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    have hh:(∑ i:Fin d,max (θ i-C i) 0)=∑ i:Fin d,max (θ i-oneBodyUpper γ w₀) 0:=by
      apply Finset.sum_congr rfl
      intro i _
      exact oneBodyClip_range γ w₀ (θ i) hγ.1 hw hz0 hzγ
    rw [hh]
    dsimp [C]
    ring
  apply hmt.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (div_nonneg (weightedEnvelope_pos _ _ _).le (sq_nonneg _))
  have hT:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>oneBodyExtendedTaylor_upper γ w₀ (θ i) hγ.1 hγ.2 hw hz0 hzγ)
  rw [hSlope] at hT
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hT
  change _≤2*a*(∑ i:Fin d,θ i)+16/γ^2*(∑ i:Fin d,(θ i)^2)
  push_cast at hT
  linarith

end
end YangEvenCuts
