import YangEvenCuts.InverseLocalTensor
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseFrame_weight_delta (e:Frame (2*n)) (A:ℝ) (T:Finset (Fin (2*n))):
    fockD (fun _=>A) (frameExteriorMap e (fockDelta T))=
      frameExteriorMap e (fockD (fun _=>A) (fockDelta T)):=by
  rw [fockD_delta,fockWeight_const,map_smul,frameExteriorMap_delta,←frameWordForm_embed,fockD_const_grade]
  simp only [Finset.length_sort]

theorem inverseFrame_weight (e:Frame (2*n)) (A:ℝ) (x:PlaneFock n):
    fockD (fun _=>A) (frameExteriorMap e x)=frameExteriorMap e (fockD (fun _=>A) x):=by
  conv_lhs=>rw [fockDelta_expansion x]
  conv_rhs=>rw [fockDelta_expansion x]
  simp only [map_sum,map_smul,inverseFrame_weight_delta]

theorem inverseLocal_frame_reduce (A B:ℝ) (p:Fin n→ℝ) (e:Frame (2*n)) (ζ:ℂ) (hζ:‖ζ‖=1)
    (x:PlaneFock n):
    ∃ x':PlaneFock n,frameExteriorMap e x'=x ∧ ‖x'‖=‖x‖ ∧
      ‖wedgeFock (fockD (fun _=>A) (inversePairedInFrame e p ζ)) (fockD (fun _=>B) x)‖=
        ‖wedgeFock (fockD (fun _=>A) (inversePairedProduct p)) (fockD (fun _=>B) x')‖:=by
  obtain ⟨x',hx⟩:=frameExteriorMap_surjective e x
  refine ⟨x',hx,?_,?_⟩
  · rw [←hx,frameExteriorMap_norm]
  · rw [←hx,inversePairedInFrame,map_smul,wedgeFock_smul_left,norm_smul,hζ,one_mul,inverseFrame_weight,inverseFrame_weight,
      ←frameExteriorMap_wedge,frameExteriorMap_norm]

end YangEvenCuts
