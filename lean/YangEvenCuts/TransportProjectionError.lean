import YangEvenCuts.TransportVolumeBound
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

theorem transport_projection_wedge_sub_left {d:ℕ} (x X y:Reused.Fk (Fin d)):
    wedgeFock (X-x) y=wedgeFock X y-wedgeFock x y:=
  (wedgeFockLeft y).map_sub X x

theorem transport_projection_wedge_sub_right {d:ℕ} (x y Y:Reused.Fk (Fin d)):
    wedgeFock x (Y-y)=wedgeFock x Y-wedgeFock x y:=
  (wedgeFockRight x).map_sub Y y

theorem transport_projection_volume_sub_first {d:ℕ} (x X y z:Reused.Fk (Fin d)):
    fullVolume X y z-fullVolume x y z=fullVolume (X-x) y z:=by
  simp only [transport_fullVolume_wedge,transport_projection_wedge_sub_left,PiLp.sub_apply]

theorem transport_projection_volume_sub_second {d:ℕ} (x y Y z:Reused.Fk (Fin d)):
    fullVolume x Y z-fullVolume x y z=fullVolume x (Y-y) z:=by
  simp only [transport_fullVolume_wedge,transport_projection_wedge_sub_right,transport_projection_wedge_sub_left,PiLp.sub_apply]

theorem transport_projection_volume_sub_third {d:ℕ} (x y z Z:Reused.Fk (Fin d)):
    fullVolume x y Z-fullVolume x y z=fullVolume x y (Z-z):=by
  simp only [transport_fullVolume_wedge,transport_projection_wedge_sub_right,PiLp.sub_apply]

theorem transport_volume_projection_error {d k l m:ℕ} (hk:k≤d) (hl:l≤d) (hm:m≤d)
    (x y z X Y Z:Reused.Fk (Fin d))
    (hx:gradeProject d k x=x) (hy:gradeProject d l y=y) (hz:gradeProject d m z=z)
    (hX:gradeProject d k X=X) (hY:gradeProject d l Y=Y) (hZ:gradeProject d m Z=Z)
    (hnx:‖x‖≤1) (hny:‖y‖≤1) (hnz:‖z‖≤1) (hnX:‖X‖≤1) (hnY:‖Y‖≤1) (hnZ:‖Z‖≤1)
    (e:ℝ) (he:0≤e) (he₁:‖X-x‖≤e) (he₂:‖Y-y‖≤e) (he₃:‖Z-z‖≤e):
    ‖fullVolume X Y Z-fullVolume x y z‖≤3*e*maxVolume d k l m:=by
  have h₁:=transport_volume_grade_bound hk hl hm (X-x) Y Z (by rw [map_sub,hX,hx]) hY hZ
  have h₂:=transport_volume_grade_bound hk hl hm x (Y-y) Z hx (by rw [map_sub,hY,hy]) hZ
  have h₃:=transport_volume_grade_bound hk hl hm x y (Z-z) hx hy (by rw [map_sub,hZ,hz])
  have hM:0≤maxVolume d k l m:=maxVolume_nonneg hk hl hm
  have h₁':‖fullVolume (X-x) Y Z‖≤e*maxVolume d k l m:=h₁.trans (by
    calc
      _≤maxVolume d k l m*e*1*1:=by gcongr
      _=_:=by ring)
  have h₂':‖fullVolume x (Y-y) Z‖≤e*maxVolume d k l m:=h₂.trans (by
    calc
      _≤maxVolume d k l m*1*e*1:=by gcongr
      _=_:=by ring)
  have h₃':‖fullVolume x y (Z-z)‖≤e*maxVolume d k l m:=h₃.trans (by
    calc
      _≤maxVolume d k l m*1*1*e:=by gcongr
      _=_:=by ring)
  rw [show fullVolume X Y Z-fullVolume x y z=
    (fullVolume X Y Z-fullVolume x Y Z)+(fullVolume x Y Z-fullVolume x y Z)+(fullVolume x y Z-fullVolume x y z) by ring,
    transport_projection_volume_sub_first,transport_projection_volume_sub_second,transport_projection_volume_sub_third]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁' h₂')) h₃').trans_eq (by ring))
end YangEvenCuts
