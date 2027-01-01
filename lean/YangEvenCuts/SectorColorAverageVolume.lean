import YangEvenCuts.SectorColorAverage
import YangEvenCuts.SectorPureOptimized
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 900000
variable {n:ℕ}

noncomputable def sectorRestrictedPureVolume (D:Finset (Fin n)) (u v w:PlaneFock n):ℂ:=
  ∑ p:SectorTriple n,if sectorTripleDisjoint p∧sectorColorOK D p then
      sectorExp (n:=n) 1 (Finset.univ\sectorTripleUnion p)*sectorTripleTerm u v w p else 0

theorem sectorColor_twirl_average_volume (D:Finset (Fin n)) (u v w:PlaneFock n)
    (j k l:ℕ) (hu:sectorPure j u) (hv:sectorPure k v) (hw:sectorPure l w):
    ∑ e:Fin n→Bool,sectorColorTwirlVolume D e u v w=
      (Fintype.card (Fin n→Bool):ℂ)*sectorRestrictedPureVolume D u v w:=by
  classical
  unfold sectorColorTwirlVolume sectorRestrictedPureVolume
  simp only [sector_pure_expand,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h:sectorTripleDisjoint p
  · simp only [h,true_and,if_true]
    by_cases hE:∃ K:Finset (Fin n),pairCoords K=Finset.univ\sectorTripleUnion p
    · obtain ⟨K,hK⟩:=hE
      by_cases h1:u p.1=0
      · simp [sectorTripleTerm,sectorTwirl_apply,h1]
      by_cases h2:v p.2.1=0
      · simp [sectorTripleTerm,sectorTwirl_apply,h2]
      by_cases h3:w p.2.2=0
      · simp [sectorTripleTerm,sectorTwirl_apply,h3]
      have hm:=sectorPure_match p h (hu _ h1).2 (hv _ h2).2 (hw _ h3).2 K hK
      rw [←Finset.mul_sum,sectorColor_pureTerm_average D u v w p h hm]
      by_cases hc:sectorColorOK D p
      · rw [if_pos hc,if_pos hc]; ring
      · rw [if_neg hc,if_neg hc,mul_zero,mul_zero]
    · rw [sectorExp_zero 1 _ (by simpa only [not_exists] using hE)]
      simp
  · simp [h]

theorem sectorRestrictedPureVolume_bound (D:Finset (Fin n)) (u v w:PlaneFock n)
    (j k l:ℕ) (hj:0<j) (hkl:l≤j+k) (hu:sectorPure j u) (hv:sectorPure k v) (hw:sectorPure l w):
    ‖sectorRestrictedPureVolume D u v w‖≤
      Real.sqrt ((2*Real.exp 3*((k:ℝ)+j)/(j:ℝ))^j)*‖u‖*‖v‖*‖w‖:=by
  let C:=Real.sqrt ((2*Real.exp 3*((k:ℝ)+j)/(j:ℝ))^j)*‖u‖*‖v‖*‖w‖
  have hC:0≤C:=by unfold C; positivity
  have H (e:Fin n→Bool):‖sectorColorTwirlVolume D e u v w‖≤C:=by
    let U:=sectorTwirl (fun i=>sectorRoot (e i)) u
    let V:=sectorTwirl (fun i=>sectorTwirlY (decide (i∈D)) (e i)) v
    let W:=sectorTwirl (fun i=>sectorTwirlZ (decide (i∈D)) (e i)) w
    have H:=sector_pure_optimized j k l hj hkl U V W (sectorTwirl_pure _ _ _ hu) (sectorTwirl_pure _ _ _ hv) (sectorTwirl_pure _ _ _ hw)
    rw [sectorTwirl_norm _ (fun i=>sectorRoot_norm (e i)),sectorTwirl_norm _ (fun i=>sectorTwirlY_norm (decide (i∈D)) (e i)),sectorTwirl_norm _ (fun i=>sectorTwirlZ_norm (decide (i∈D)) (e i))] at H
    apply le_of_sq_le_sq _ hC
    change ‖sectorPureVolume U V W‖^2≤C^2
    unfold C
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    convert H using 1
    ring
  have Hsum:=norm_sum_le (Finset.univ:Finset (Fin n→Bool)) (fun e=>sectorColorTwirlVolume D e u v w)
  have Hb:=Finset.sum_le_sum (s:=Finset.univ) (fun e _=>H e)
  have HE:=Hsum.trans Hb
  rw [sectorColor_twirl_average_volume D u v w j k l hu hv hw,norm_mul,Complex.norm_natCast,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at HE
  exact le_of_mul_le_mul_left HE (by positivity:0<(Fintype.card (Fin n→Bool):ℝ))

end YangEvenCuts
