import YangEvenCuts.WedgeFockNorm
import YangEvenCuts.WeightedOverlapBound

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

theorem fockD_real {ι:Type*} [Fintype ι] [LinearOrder ι] (b:ι→ℝ) (x:Reused.Fk ι)
    (hx:∀ S,star (x S)=x S) : ∀ S,star (fockD b x S)=fockD b x S := by
  intro S
  rw [fockD_apply,star_mul,fockWeight_real,hx,mul_comm]

theorem fockD_grade_support {ι:Type*} [Fintype ι] [LinearOrder ι] (b:ι→ℝ) (x:Reused.Fk ι) (p:ℕ)
    (hx:∀ S,S.card≠p→x S=0) : ∀ S,S.card≠p→fockD b x S=0 := by
  intro S hs
  rw [fockD_apply,hx S hs,mul_zero]

theorem weightedLeftVec_eq_overlap (d:ℕ) (u v:Fin d→ℝ) (x:Reused.Fk (Fin d)) :
    weightedLeftVec u v x=overlapLeft (fun i=>u i+v i) (fockD (fun i=>weightedA (u i) (v i)) x) := by
  unfold weightedLeftVec overlapLeft
  simp only [← mul_apply_eq_comp,fockD_mul]

theorem weightedRightVec_eq_overlap (d:ℕ) (u v:Fin d→ℝ) (y:Reused.Fk (Fin d)) :
    weightedRightVec u v y=overlapRight (fun i=>u i+v i) (fockD (fun i=>weightedB (u i) (v i)) y) := by
  unfold weightedRightVec overlapRight
  simp only [← mul_apply_eq_comp,fockD_mul]

/-- Exact weighted multiplication inequality for real homogeneous
inputs of even degrees (in fact only the second degree must be even). -/
theorem weightedWedge_real_homogeneous {d:ℕ} (u v:Fin d→ℝ) (x y:Reused.Fk (Fin d)) (p q:ℕ)
    (hu:∀ i,0<u i) (hv:∀ i,0<v i)
    (hxr:∀ S,star (x S)=x S) (hyr:∀ S,star (y S)=y S)
    (hx:∀ S,S.card≠p→x S=0) (hy:∀ S,S.card≠q→y S=0) (hq:Even q) :
    ‖wedgeFock (fockD (fun i=>weightedA (u i) (v i)) x)
      (fockD (fun i=>weightedB (u i) (v i)) y)‖^2≤
      (∏ i:Fin d,dilationG (u i))*‖x‖^2*‖y‖^2 := by
  have H:=weightedOverlap_bound u v x y p q hu hv hxr hyr hx hy
  rw [weightedLeftVec_eq_overlap,weightedRightVec_eq_overlap,
    wedgeOverlap_norm_eq _ (fun i=>add_pos (hu i) (hv i)) _ _ p q
      (fockD_real _ _ hxr) (fockD_real _ _ hyr)
      (fockD_grade_support _ _ p hx) (fockD_grade_support _ _ q hy) hq,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at H
  exact H

noncomputable def weightGrade {d k:ℕ} (b:Fin d→ℝ) (x:Form d k) : Form d k :=
  fun I=>fockWeight b I.val*x I

theorem weightGrade_embed {d k:ℕ} (b:Fin d→ℝ) (x:Form d k) :
    gradeEmbed (weightGrade b x)=fockD b (gradeEmbed x) := by
  ext S
  rw [fockD_apply,gradeEmbed_at,gradeEmbed_at]
  split_ifs <;> simp [weightGrade]

theorem gradeEmbed_real {d k:ℕ} (x:Form d k) (hx:∀ I,star (x I)=x I) :
    ∀ S,star (gradeEmbed x S)=gradeEmbed x S := by
  intro S
  rw [gradeEmbed_at]
  split_ifs <;> simp [hx]

theorem gradeEmbed_support {d k:ℕ} (x:Form d k) :
    ∀ S,S.card≠k→gradeEmbed x S=0 := by
  intro S hs
  simp [gradeEmbed_at,hs]

theorem weightedWedge_grade_real {d p q:ℕ} (u v:Fin d→ℝ) (x:Form d p) (y:Form d q)
    (hu:∀ i,0<u i) (hv:∀ i,0<v i)
    (hxr:∀ I,star (x I)=x I) (hyr:∀ I,star (y I)=y I) (hq:Even q) :
    normSq (wedge (weightGrade (fun i=>weightedA (u i) (v i)) x)
      (weightGrade (fun i=>weightedB (u i) (v i)) y))≤
      (∏ i:Fin d,dilationG (u i))*normSq x*normSq y := by
  have H:=weightedWedge_real_homogeneous u v (gradeEmbed x) (gradeEmbed y) p q hu hv
    (gradeEmbed_real x hxr) (gradeEmbed_real y hyr) (gradeEmbed_support x) (gradeEmbed_support y) hq
  rw [← weightGrade_embed,← weightGrade_embed,wedgeFock_grade,gradeEmbed_norm,gradeEmbed_norm,gradeEmbed_norm] at H
  exact H

end YangEvenCuts
