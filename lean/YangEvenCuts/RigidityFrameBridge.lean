import YangEvenCuts.SubsetTangentAll
import YangEvenCuts.SectorTripleCommonEndpoint
import YangEvenCuts.RigidityStringBridge
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityFrame_grade (p:ℕ) (e:Frame (2*n)) (x:PlaneFock n) (hx:sectorGradeSupport p x):
    sectorGradeSupport p (frameExteriorMap e x):=by
  obtain ⟨u,rfl⟩:∃ u:Form (2*n) (2*p),gradeEmbed u=x:=(stringGrade_mem p x).mp ((rigidity_stringGrade_iff p x).mpr hx)
  intro S hS
  by_contra H
  exact hS (frameExteriorMap_grade e u S H)

theorem rigidityFrame_reverse (e:Frame (2*n)) (x:PlaneFock n):
    frameExteriorMap (inverseModeFrame e) (frameExteriorMap e x)=x:=by
  have H:=inverseModeFrame_inverse e (frameExteriorMap e x)
  have H':‖frameExteriorMap e (frameExteriorMap (inverseModeFrame e) (frameExteriorMap e x)-x)‖=0:=by
    rw [map_sub,H,sub_self,norm_zero]
  rw [frameExteriorMap_norm,norm_eq_zero,sub_eq_zero] at H'
  exact H'

theorem rigidityFrame_volume (r s t:ℕ) (hn:n=r+s+t) (e:Frame (2*n)) (x y z:PlaneFock n)
    (hx:sectorGradeSupport r x) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport t z):
    ‖fullVolume (frameExteriorMap e x) (frameExteriorMap e y) (frameExteriorMap e z)‖=‖fullVolume x y z‖:=by
  subst n
  obtain ⟨X,rfl⟩:∃ u:Form (2*(r+s+t)) (2*r),gradeEmbed u=x:=(stringGrade_mem r x).mp ((rigidity_stringGrade_iff r x).mpr hx)
  obtain ⟨Y,rfl⟩:∃ u:Form (2*(r+s+t)) (2*s),gradeEmbed u=y:=(stringGrade_mem s y).mp ((rigidity_stringGrade_iff s y).mpr hy)
  obtain ⟨Z,rfl⟩:∃ u:Form (2*(r+s+t)) (2*t),gradeEmbed u=z:=(stringGrade_mem t z).mp ((rigidity_stringGrade_iff t z).mpr hz)
  rw [←frameExteriorForm_embed,←frameExteriorForm_embed,←frameExteriorForm_embed,←volume3_fullVolume,←volume3_fullVolume]
  exact frameExterior_volume3_norm e X Y Z

noncomputable def rigidityFrameCompose (e f:Frame (2*n)):Frame (2*n) where
  vec i:=frameExteriorForm e (f.vec i)
  orthonormal i j:=by
    rw [←gradeEmbed_inner,frameExteriorForm_embed,frameExteriorForm_embed,frameExteriorMap_inner,gradeEmbed_inner,f.orthonormal]

theorem rigidityFrame_flat (e f:Frame (2*n)):
    frameExteriorForm e (flatTwoForm f)=flatTwoForm (rigidityFrameCompose e f):=by
  have H (g:Frame (2*n)):flatTwoForm g=∑ i:Fin n,wedge (g.vec ⟨2*i.val,by omega⟩) (g.vec ⟨2*i.val+1,by omega⟩):=by
    funext I
    simp only [flatTwoForm,Finset.sum_apply]
  rw [H f,H (rigidityFrameCompose e f)]
  change (frameExteriorFormLinear e 2) _=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change frameExteriorForm e (wedge (f.vec ⟨2*i.val,by omega⟩) (f.vec ⟨2*i.val+1,by omega⟩))=wedge (frameExteriorForm e (f.vec ⟨2*i.val,by omega⟩)) (frameExteriorForm e (f.vec ⟨2*i.val+1,by omega⟩))
  exact frameExteriorForm_wedge e _ _

theorem rigidityFrame_Q (e:Frame (2*n)) (v:Form (2*n) 2) (j:ℕ):
    frameExteriorMap e (gradeEmbed (Q v j))=gradeEmbed (Q (frameExteriorForm e v) j):=by
  unfold Q normForm
  have hn:normSq (twoPower (frameExteriorForm e v) j)=normSq (twoPower v j):=by
    rw [←gradeEmbed_norm,inverseFrame_twoPower_embed,frameExteriorMap_norm,gradeEmbed_norm]
  rw [hn]
  -- scalar multiplication here is complex after coercion
  change frameExteriorMap e (gradeEmbed ((((Real.sqrt (normSq (twoPower v j)))⁻¹:ℝ):ℂ) • twoPower v j))=
    gradeEmbed ((((Real.sqrt (normSq (twoPower v j)))⁻¹:ℝ):ℂ) • twoPower (frameExteriorForm e v) j)
  rw [gradeEmbed_smul,gradeEmbed_smul,map_smul,inverseFrame_twoPower_embed]

theorem rigidityFrame_common (r s t:ℕ) (e f:Frame (2*n)) (x y z:PlaneFock n) (a b c:ℂ)
    (hx:frameExteriorMap (inverseModeFrame e) x=a • gradeEmbed (Q (flatTwoForm f) r))
    (hy:frameExteriorMap (inverseModeFrame e) y=b • gradeEmbed (Q (flatTwoForm f) s))
    (hz:frameExteriorMap (inverseModeFrame e) z=c • gradeEmbed (Q (flatTwoForm f) t)):
    x=a • gradeEmbed (Q (flatTwoForm (rigidityFrameCompose e f)) r) ∧
    y=b • gradeEmbed (Q (flatTwoForm (rigidityFrameCompose e f)) s) ∧
    z=c • gradeEmbed (Q (flatTwoForm (rigidityFrameCompose e f)) t):=by
  refine ⟨?_,?_,?_⟩
  · rw [←inverseModeFrame_inverse e x,hx,map_smul,rigidityFrame_Q,rigidityFrame_flat]
  · rw [←inverseModeFrame_inverse e y,hy,map_smul,rigidityFrame_Q,rigidityFrame_flat]
  · rw [←inverseModeFrame_inverse e z,hz,map_smul,rigidityFrame_Q,rigidityFrame_flat]

end YangEvenCuts
