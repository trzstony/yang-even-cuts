import YangEvenCuts.TransportWeightedY
import YangEvenCuts.TransportTriangleCollapse
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def transportWeightedComponent (w:Form (2*n) 2) (b h:ℕ) (K u:ℝ) (x:PlaneFock n):PlaneFock n:=by
  classical
  exact if h∈transportYSupport n b K then transportWeightedSlot b (transportYComponent w b h u x) else 0

theorem transportWeightedComponent_sum (w:Form (2*n) 2) (b:ℕ) (K u:ℝ) (x:PlaneFock n):
    transportWeightedSlot b (transportY w b K u x)=
      ∑ h∈Finset.range (n+1),transportWeightedComponent w b h K u x:=by
  classical
  rw [transportWeightedSlot_sum]
  unfold transportWeightedComponent
  rw [←Finset.sum_filter]
  congr 1
  unfold transportYSupport
  ext h
  simp only [Finset.mem_filter]
  tauto

theorem transportWeightedComponent_grade (w:Form (2*n) 2) (b h:ℕ) (K u:ℝ) (x:PlaneFock n)
    (hx:gradeProject (2*n) (2*b) x=x):
    gradeProject (2*n) (2*h) (transportWeightedComponent w b h K u x)=transportWeightedComponent w b h K u x:=by
  classical
  unfold transportWeightedComponent
  split_ifs
  · rw [transportWeightedSlot_grade b _ (transportYComponent_grade w b h u x hx),
      map_smul,transportYComponent_grade w b h u x hx]
  · exact map_zero _

theorem transport_fullVolume_grade_zero {d h i j:ℕ} (x y z:Reused.Fk (Fin d))
    (hx:gradeProject d h x=x) (hy:gradeProject d i y=y) (hz:gradeProject d j z=z)
    (hne:h+i+j≠d):fullVolume x y z=0:=by
  obtain ⟨X,hX⟩:=transport_grade_fixed_exists x hx
  obtain ⟨Y,hY⟩:=transport_grade_fixed_exists y hy
  obtain ⟨Z,hZ⟩:=transport_grade_fixed_exists z hz
  rw [←hX,←hY,←hZ]
  unfold fullVolume
  have he : coefficientWedge (WithLp.ofLp (gradeEmbed X)) (WithLp.ofLp (gradeEmbed Y))=
      WithLp.ofLp (gradeEmbed (wedge X Y)) := funext (coefficientWedge_grade X Y)
  rw [he,coefficientWedge_grade]
  exact gradeEmbed_support _ _ (by simpa using hne.symm)

theorem transport_weighted_volume_expansion (w:Form (2*n) 2) (r s t:ℕ) (K u v q:ℝ) (x y z:PlaneFock n)
    (hx:gradeProject (2*n) (2*r) x=x) (hy:gradeProject (2*n) (2*s) y=y)
    (hz:gradeProject (2*n) (2*t) z=z):
    transportWeightedVolume r s t (transportY w r K u x) (transportY w s K v y) (transportY w t K q z)=
      ∑ p∈transportMultiTriangle n,fullVolume
        (transportWeightedComponent w r p.1 K u x) (transportWeightedComponent w s p.2 K v y)
        (transportWeightedComponent w t (n-p.1-p.2) K q z):=by
  unfold transportWeightedVolume
  rw [transportWeightedComponent_sum,transportWeightedComponent_sum,transportWeightedComponent_sum]
  simp only [transport_fullVolume_wedge,wedgeFock_sum_left,wedgeFock_sum_right,WithLp.ofLp_sum,Finset.sum_apply]
  let F:=fun i j q₁=>fullVolume (transportWeightedComponent w r i K u x)
      (transportWeightedComponent w s j K v y) (transportWeightedComponent w t q₁ K q z)
  let S:=Finset.range (n+1)
  change (∑ k∈S,∑ j∈S,∑ i∈S,F i j k)=∑ p∈transportMultiTriangle n,F p.1 p.2 (n-p.1-p.2)
  calc
    _ = ∑ j∈S,∑ k∈S,∑ i∈S,F i j k:=Finset.sum_comm
    _ = ∑ j∈S,∑ i∈S,∑ k∈S,F i j k:=by
          apply Finset.sum_congr rfl; intro j hj; exact Finset.sum_comm
    _ = ∑ i∈S,∑ j∈S,∑ k∈S,F i j k:=Finset.sum_comm
    _ = _:=transport_triangle_collapse n F (fun i j k hne=>
      transport_fullVolume_grade_zero _ _ _
        (transportWeightedComponent_grade w r i K u x hx)
        (transportWeightedComponent_grade w s j K v y hy)
        (transportWeightedComponent_grade w t k K q z hz) (by omega))

end YangEvenCuts
