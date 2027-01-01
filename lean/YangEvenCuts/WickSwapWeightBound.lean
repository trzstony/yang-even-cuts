import YangEvenCuts.WickSwapExpansion

namespace YangEvenCuts
open scoped BigOperators
section
variable {d J a c:ℕ}

theorem wickSwapWeight_norm (b B:ℝ) (hB:0<B) (hJ:1≤J)
    (v:Form (d+d) a) (u:Form (d+d) c) (x:WickLossIndex d a c) :
    ‖wickSwapWeight b B J v u x‖=
      (wickDrop B J a x.1.val*wickDrop B J c x.1.val)*
      (‖wickClosedWeight 1 b a (wickLossIndex_pair x).1 *
        wickClosedWeight (-1) b (a-(wickLossIndex_pair x).1.card) (wickLossIndex_pair x).2‖*
        ‖wickLeftResidual (wickLossIndex_pair x).2 (wickLeftResidual (wickLossIndex_pair x).1 (gradeEmbed v))‖*
        ‖wickRightResidual (wickLossIndex_pair x).2 (wickRightResidual (wickLossIndex_pair x).1 (gradeEmbed u))‖) := by
  unfold wickSwapWeight
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  · ring
  · exact mul_nonneg (mul_nonneg (mul_nonneg (wickDrop_nonneg hB hJ _ _) (wickDrop_nonneg hB hJ _ _)) (norm_nonneg _)) (norm_nonneg _)

theorem wickDoubleCost_nonneg (b:ℝ) (a l k:ℕ) (v u:Reused.Fk (WickLabel d)) :
    0≤wickDoubleCost b a l k v u:=by
  rw [wickDoubleCost_eq]
  positivity

theorem wickSwapWeight_sum (b B:ℝ) (hB:0<B) (hJ:1≤J) (hb:0≤b) (hb':b≤1)
    (ha:a≤2*J) (hc:c≤2*J) (v:Form (d+d) a) (u:Form (d+d) c) :
    (∑ x:WickLossIndex d a c,‖wickSwapWeight b B J v u x‖)≤
      (∑ h∈Finset.Icc 1 (min a c),wickSwapTerm B J a c h)*‖gradeEmbed v‖*‖gradeEmbed u‖ := by
  classical
  rw [Fintype.sum_sigma,Finset.sum_mul,Finset.sum_mul]
  have hr:(∑ h∈Finset.Icc 1 (min a c),wickSwapTerm B J a c h*‖gradeEmbed v‖*‖gradeEmbed u‖)=
      ∑ h:{h:ℕ // h∈Finset.Icc 1 (min a c)},wickSwapTerm B J a c h.val*‖gradeEmbed v‖*‖gradeEmbed u‖:=
    (Finset.sum_coe_sort (Finset.Icc 1 (min a c)) (fun h=>wickSwapTerm B J a c h*‖gradeEmbed v‖*‖gradeEmbed u‖)).symm
  rw [hr]
  apply Finset.sum_le_sum
  intro h _
  rw [Fintype.sum_sigma]
  have hsum (l:{l:ℕ // l∈Finset.Icc 1 h.val}) :
      (∑ p:DetIndex (d+d) l.val×DetIndex (d+d) (h.val-l.val),
        ‖wickSwapWeight b B J v u ⟨h,l,p⟩‖)=
      (wickDrop B J a h.val*wickDrop B J c h.val)*
        wickDoubleCost b a l.val (h.val-l.val) (gradeEmbed v) (gradeEmbed u) := by
    rw [Fintype.sum_prod_type,wickDoubleCost_eq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro K _
    exact wickSwapWeight_norm b B hB hJ v u ⟨h,l,(I,K)⟩
  simp_rw [hsum,←Finset.mul_sum]
  rw [Finset.sum_coe_sort (Finset.Icc 1 h.val) (fun l=>wickDoubleCost b a l (h.val-l) (gradeEmbed v) (gradeEmbed u))]
  have hl:Finset.Icc 1 h.val⊆Finset.range (h.val+1):=by
    intro l hl
    have hh:=Finset.mem_Icc.mp hl
    exact Finset.mem_range.mpr (by omega)
  have hcost:=Finset.sum_le_sum_of_subset_of_nonneg hl
    (fun l _ _=>wickDoubleCost_nonneg b a l (h.val-l) (gradeEmbed v) (gradeEmbed u))
  have hdrop:0≤wickDrop B J a h.val*wickDrop B J c h.val:=
    mul_nonneg (wickDrop_nonneg hB hJ _ _) (wickDrop_nonneg hB hJ _ _)
  calc
    _ ≤ (wickDrop B J a h.val*wickDrop B J c h.val)*
      (∑ l∈Finset.range (h.val+1),wickDoubleCost b a l (h.val-l) (gradeEmbed v) (gradeEmbed u)):=
      mul_le_mul_of_nonneg_left hcost hdrop
    _ ≤ (wickDrop B J a h.val*wickDrop B J c h.val)*
      ((8*(J:ℝ))^h.val*‖gradeEmbed v‖*‖gradeEmbed u‖):=
      mul_le_mul_of_nonneg_left (wickDoubleCost_total b hb hb' v u ha hc (h:=h.val)) hdrop
    _ = _:=by unfold wickSwapTerm; ring

theorem wickSwapWeight_pair_bound {q:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B:ℝ) (hB:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1)
    (ha:a≤2*wickJ q) (hc:c≤2*wickJ q) (he:Even a)
    (v:Form (d+d) a) (u:Form (d+d) c) (hv:‖gradeEmbed v‖≤1) (hu:‖gradeEmbed u‖≤1) :
    (∑ x:WickLossIndex d a c,‖wickSwapWeight b B (wickJ q) v u x‖)+
    (∑ x:WickLossIndex d c a,‖wickSwapWeight b B (wickJ q) u v x‖)≤(q:ℝ)^(-(2/5:ℝ)) := by
  have hq0:0<(q:ℝ):=by positivity
  have hB0:0<B:=by linarith
  have hJ:1≤wickJ q:=(wickStableNumeric hq hlarge).1
  have hh:=wickSwapWeight_sum b B hB0 hJ hb hb' ha hc v u
  have hh':=wickSwapWeight_sum b B hB0 hJ hb hb' hc ha u v
  have hsym (h:ℕ):wickSwapTerm B (wickJ q) c a h=wickSwapTerm B (wickJ q) a c h:=by unfold wickSwapTerm; ring
  simp_rw [min_comm c a,hsym] at hh'
  let C:=∑ h∈Finset.Icc 1 (min a c),wickSwapTerm B (wickJ q) a c h
  have hC:0≤C:=Finset.sum_nonneg (fun h _=>wickSwapTerm_nonneg hB0 hJ a c h)
  calc
    _ ≤ C*‖gradeEmbed v‖*‖gradeEmbed u‖+C*‖gradeEmbed u‖*‖gradeEmbed v‖:=add_le_add hh hh'
    _ ≤ C*1*1+C*1*1:=by gcongr
    _ = 2*C:=by ring
    _ ≤ _:=wickSwap_numeric_sum hq hlarge hB ha hc he

end
end YangEvenCuts
