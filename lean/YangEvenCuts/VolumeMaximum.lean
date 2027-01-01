import YangEvenCuts.VolumeSymmetry
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Existence and meaning of the exact maximum volume at fixed
exterior degrees. F in the paper is the square of this maximum. -/
namespace YangEvenCuts
open scoped BigOperators
open Set

theorem grade_unit_exists {d k:ℕ} (hk:k≤d) : ∃ x:HilbertForm d k,‖x‖=1 := by
  classical
  have hn : 0<Fintype.card (DetIndex d k) := by rw [detIndex_card]; exact Nat.choose_pos hk
  haveI : Nonempty (DetIndex d k) := Fintype.card_pos_iff.mp hn
  let I : DetIndex d k := Classical.choice inferInstance
  refine ⟨EuclideanSpace.single I 1,?_⟩
  simp

theorem continuous_grade_coord {d k:ℕ} (I:Finset (Fin d)) :
    Continuous (fun x:HilbertForm d k => gradeEmbed (WithLp.ofLp x) I) := by
  classical
  by_cases h:I.card=k
  · have he : (fun x:HilbertForm d k => gradeEmbed (WithLp.ofLp x) I)=(fun x => x ⟨I,h⟩) := by
      funext x; rw [gradeEmbed_at,dif_pos h]
    rw [he]
    exact PiLp.continuous_apply 2 (fun _ : DetIndex d k => ℂ) ⟨I,h⟩
  · have he : (fun x:HilbertForm d k => gradeEmbed (WithLp.ofLp x) I)=(fun _ => (0:ℂ)) := by
      funext x; rw [gradeEmbed_at,dif_neg h]
    rw [he]
    exact continuous_const

theorem continuous_fullVolume_grade {d k l m:ℕ} :
    Continuous (fun p:HilbertForm d k × HilbertForm d l × HilbertForm d m =>
      fullVolume (gradeEmbed (WithLp.ofLp p.1)) (gradeEmbed (WithLp.ofLp p.2.1)) (gradeEmbed (WithLp.ofLp p.2.2))) := by
  unfold fullVolume coefficientWedge
  apply continuous_finsetSum; intro I _
  apply continuous_finsetSum; intro J _
  apply Continuous.mul _ ((continuous_grade_coord J).comp (continuous_snd.comp continuous_snd))
  apply Continuous.mul continuous_const
  apply continuous_finsetSum; intro K _
  apply continuous_finsetSum; intro L _
  exact ((continuous_const.mul ((continuous_grade_coord K).comp continuous_fst)).mul
    ((continuous_grade_coord L).comp (continuous_fst.comp continuous_snd)))

noncomputable def gradeUnitTriples (d k l m:ℕ) : Set (HilbertForm d k × HilbertForm d l × HilbertForm d m) :=
  Metric.sphere 0 1 ×ˢ (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1)

theorem gradeUnitTriples_compact (d k l m:ℕ) : IsCompact (gradeUnitTriples d k l m) := by
  unfold gradeUnitTriples
  exact (isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))

theorem gradeUnitTriples_nonempty {d k l m:ℕ} (hk:k≤d) (hl:l≤d) (hm:m≤d) :
    (gradeUnitTriples d k l m).Nonempty := by
  obtain ⟨x,hx⟩ := grade_unit_exists hk
  obtain ⟨y,hy⟩ := grade_unit_exists hl
  obtain ⟨z,hz⟩ := grade_unit_exists hm
  exact ⟨(x,y,z),by simp [gradeUnitTriples,Metric.mem_sphere,dist_zero_right,hx,hy,hz]⟩

noncomputable def fullVolumeAbs {d k l m:ℕ}
    (p:HilbertForm d k × HilbertForm d l × HilbertForm d m) : ℝ :=
  ‖fullVolume (gradeEmbed (WithLp.ofLp p.1)) (gradeEmbed (WithLp.ofLp p.2.1)) (gradeEmbed (WithLp.ofLp p.2.2))‖

theorem fullVolumeAbs_continuous {d k l m:ℕ} :
    Continuous (fullVolumeAbs (d:=d) (k:=k) (l:=l) (m:=m)) :=
  continuous_fullVolume_grade.norm

noncomputable def maxVolume (d k l m:ℕ) : ℝ :=
  sSup (fullVolumeAbs '' gradeUnitTriples d k l m)

theorem maxVolume_attained {d k l m:ℕ} (hk:k≤d) (hl:l≤d) (hm:m≤d) :
    ∃ p:HilbertForm d k × HilbertForm d l × HilbertForm d m,
      p∈gradeUnitTriples d k l m ∧ fullVolumeAbs p=maxVolume d k l m := by
  have hc := gradeUnitTriples_compact d k l m
  have hne := gradeUnitTriples_nonempty hk hl hm
  obtain ⟨p,hp,hmax⟩ := hc.exists_isMaxOn hne fullVolumeAbs_continuous.continuousOn
  have hb : BddAbove (fullVolumeAbs '' gradeUnitTriples d k l m) := ⟨fullVolumeAbs p,by
    intro r hr; obtain ⟨q,hq,rfl⟩ := hr; exact hmax hq⟩
  refine ⟨p,hp,le_antisymm (le_csSup hb ⟨p,hp,rfl⟩) (csSup_le ⟨fullVolumeAbs p,p,hp,rfl⟩ ?_)⟩
  intro r hr
  obtain ⟨q,hq,rfl⟩ := hr
  exact hmax hq

theorem maxVolume_upper {d k l m:ℕ} (hk:k≤d) (hl:l≤d) (hm:m≤d)
    (x:HilbertForm d k) (y:HilbertForm d l) (z:HilbertForm d m)
    (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1) :
    fullVolumeAbs (x,y,z)≤maxVolume d k l m := by
  have hb := ((gradeUnitTriples_compact d k l m).image fullVolumeAbs_continuous).bddAbove
  apply le_csSup hb
  exact ⟨(x,y,z),by simp [gradeUnitTriples,Metric.mem_sphere,dist_zero_right,hx,hy,hz],rfl⟩

end YangEvenCuts
