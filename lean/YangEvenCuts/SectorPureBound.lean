import YangEvenCuts.SectorFillWeighted
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n:ℕ}

noncomputable def sectorPureVolume (u v w:PlaneFock n):ℂ:=
  wedgeFock (sectorExp 1) (wedgeFock u (wedgeFock v w)) Finset.univ

theorem sectorExp_move (a:ℝ) (x y:PlaneFock n):
    wedgeFock x (wedgeFock (sectorExp a) y)=wedgeFock (sectorExp a) (wedgeFock x y):=by
  rw [←wedgeFock_assoc,←wedgeFock_even_comm_all (sectorExp a) x (sectorExp_even a),wedgeFock_assoc]

theorem sectorExp_three (a b c:ℝ) (u v w:PlaneFock n) (hs:a+b+c=1):
    wedgeFock (wedgeFock (sectorExp a) u) (wedgeFock (wedgeFock (sectorExp b) v) (wedgeFock (sectorExp c) w))=
      wedgeFock (sectorExp 1) (wedgeFock u (wedgeFock v w)):=by
  calc
    _=wedgeFock (sectorExp a) (wedgeFock u (wedgeFock (sectorExp b) (wedgeFock v (wedgeFock (sectorExp c) w)))):=by simp only [wedgeFock_assoc]
    _=wedgeFock (sectorExp a) (wedgeFock (sectorExp b) (wedgeFock u (wedgeFock v (wedgeFock (sectorExp c) w)))):=by rw [sectorExp_move b u]
    _=wedgeFock (sectorExp a) (wedgeFock (sectorExp b) (wedgeFock u (wedgeFock (sectorExp c) (wedgeFock v w)))):=by rw [sectorExp_move c v]
    _=wedgeFock (sectorExp a) (wedgeFock (sectorExp b) (wedgeFock (sectorExp c) (wedgeFock u (wedgeFock v w)))):=by rw [sectorExp_move c u]
    _=wedgeFock (sectorExp 1) (wedgeFock u (wedgeFock v w)):=by
      rw [←wedgeFock_assoc (sectorExp b) (sectorExp c),sectorExp_mul,←wedgeFock_assoc (sectorExp a) (sectorExp (b+c)),sectorExp_mul,show a+(b+c)=1 by linarith]

theorem sector_pure_single_bound (a b c:ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (hs:a+b+c=1)
    (j k l:ℕ) (u v w:PlaneFock n) (hu:sectorPure j u) (hv:sectorPure k v) (hw:sectorPure l w):
    ‖sectorPureVolume u v w‖^2*(a/(1-a))^j*(b/(1-b))^k*(c/(1-c))^l≤‖u‖^2*‖v‖^2*‖w‖^2:=by
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have hc1:c<1:=by linarith
  let L:List (FractionInput (2*n)):=[(a,sectorFill a u),(b,sectorFill b v),(c,sectorFill c w)]
  have hL:validFractionInputs L:=by
    intro p hp
    change p∈[(a,sectorFill a u),(b,sectorFill b v),(c,sectorFill c w)] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨ha,sectorFill_even a u j hu⟩
    · exact ⟨hb,sectorFill_even b v k hv⟩
    · exact ⟨hc,sectorFill_even c w l hw⟩
  have hsum:fractionSum L=1:=by unfold L fractionSum; simp; linarith
  have H:=manyFraction_volume_squared L (by simp [L]) hL hsum
  have hnU:‖sectorFill a u‖^2=‖u‖^2:=sectorFill_norm a ha.le ha1.le u (fun M hM=>(hu M hM).2)
  have hnV:‖sectorFill b v‖^2=‖v‖^2:=sectorFill_norm b hb.le hb1.le v (fun M hM=>(hv M hM).2)
  have hnW:‖sectorFill c w‖^2=‖w‖^2:=sectorFill_norm c hc.le hc1.le w (fun M hM=>(hw M hM).2)
  let R:ℝ:=(fracNormScale a)^n*(fracNormScale b)^n*(fracNormScale c)^n
  let D:ℝ:=sectorSingleFactor a j*sectorSingleFactor b k*sectorSingleFactor c l
  have hR:0<R:=by unfold R; positivity [fracNormScale_pos a ha1,fracNormScale_pos b hb1,fracNormScale_pos c hc1]
  have hD:0<D:=by unfold D; positivity [sectorSingleFactor_pos a ha ha1 j,sectorSingleFactor_pos b hb hb1 k,sectorSingleFactor_pos c hc hc1 l]
  have he:fractionWeightedProduct L Finset.univ=((R*D:ℝ):ℂ)*sectorPureVolume u v w:=by
    unfold L
    change wedgeFock (fockD (fun _=>fractionV a) (sectorFill a u)) (wedgeFock (fockD (fun _=>fractionV b) (sectorFill b v)) (fockD (fun _=>fractionV c) (sectorFill c w))) Finset.univ=_
    rw [sectorFill_weighted a ha ha1 u j hu,sectorFill_weighted b hb hb1 v k hv,sectorFill_weighted c hc hc1 w l hw]
    simp only [wedgeFock_smul_left,wedgeFock_smul_right,smul_smul,PiLp.smul_apply]
    rw [sectorExp_three a b c u v w hs]
    unfold R D sectorPureVolume
    push_cast
    simp only [smul_eq_mul]
    ring
  have hscale:fractionScaleProd L=R^2*(‖u‖^2*‖v‖^2*‖w‖^2):=by
    unfold L fractionScaleProd
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [hnU,hnV,hnW]
    unfold R
    have hpow (x:ℝ):x^(2*n)=(x^n)^2:=by rw [←pow_mul,Nat.mul_comm]
    rw [hpow (fracNormScale a),hpow (fracNormScale b),hpow (fracNormScale c)]
    ring
  rw [he,hscale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hR hD),mul_pow,mul_pow] at H
  have H':D^2*‖sectorPureVolume u v w‖^2≤‖u‖^2*‖v‖^2*‖w‖^2:=by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
    nlinarith only [H]
  unfold D at H'
  rw [mul_pow,mul_pow,sectorSingleFactor_sq a ha ha1 j,sectorSingleFactor_sq b hb hb1 k,sectorSingleFactor_sq c hc hc1 l] at H'
  nlinarith only [H']

end YangEvenCuts
