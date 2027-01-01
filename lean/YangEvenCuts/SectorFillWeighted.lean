import YangEvenCuts.SectorFillWedge
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 800000
variable {n:ℕ}

noncomputable def sectorSingleFactor (a:ℝ) (j:ℕ):ℝ:=
    (fractionV a/fracNormScale a)^(2*j)

theorem sectorSingleFactor_pos (a:ℝ) (ha:0<a) (ha1:a<1) (j:ℕ):
    0<sectorSingleFactor a j:=by
  unfold sectorSingleFactor
  positivity [fractionV_pos a ha ha1,fracNormScale_pos a ha1]

theorem sectorSingleFactor_sq (a:ℝ) (ha:0<a) (ha1:a<1) (j:ℕ):
    sectorSingleFactor a j^2=(a/(1-a))^j:=by
  unfold sectorSingleFactor
  rw [←pow_mul,show 2*j*2=4*j by omega,pow_mul,div_pow,fractionV_four a ha ha1]
  have hF:fracNormScale a^4=(1-a)^2:=by
    unfold fracNormScale
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by linarith)]
  rw [hF,show a*(1-a)/(1-a)^2=a/(1-a) by field_simp]

theorem sectorFill_weight_scalar (a:ℝ) (ha:0<a) (ha1:a<1) (f j e N:ℕ)
    (hN:N=f+2*j+e):
    (fractionV a)^(2*j+2*f)*sectorFillWeight a f e=
      (fracNormScale a)^N*sectorSingleFactor a j*a^f:=by
  have hV:0<fractionV a:=fractionV_pos a ha ha1
  have hF:0<fracNormScale a:=fracNormScale_pos a ha1
  have H:fractionV a^2*Real.sqrt a=fracNormScale a*a:=by
    rw [fractionV_squared_scale a ha ha1]
    unfold fracNormScale
    rw [show 1-(1-a)=a by ring,mul_comm (Real.sqrt a) (Real.sqrt (1-a)),mul_assoc,Real.mul_self_sqrt ha.le]
  unfold sectorFillWeight sectorSingleFactor
  change fractionV a^(2*j+2*f)*(Real.sqrt a^f*fracNormScale a^e)=_
  rw [pow_add,pow_mul]
  have hpow:(fractionV a^2)^f*Real.sqrt a^f=(fracNormScale a*a)^f:=by rw [←mul_pow,H]
  calc
    _ = fractionV a^(2*j)*((fractionV a^2)^f*Real.sqrt a^f)*fracNormScale a^e := by rw [pow_mul]; ring
    _ = fractionV a^(2*j)*(fracNormScale a*a)^f*fracNormScale a^e:=by rw [hpow]
    _ = _ :=by
      rw [hN,pow_add,pow_add,mul_pow,div_pow]
      field_simp
      <;> ring

theorem sectorFill_weighted (a:ℝ) (ha:0<a) (ha1:a<1) (u:PlaneFock n) (j:ℕ) (hu:sectorPure j u):
    fockD (fun _=>fractionV a) (sectorFill a u)=
      (((fracNormScale a)^n*sectorSingleFactor a j:ℝ):ℂ) • wedgeFock (sectorExp a) u:=by
  ext S
  rw [fockD_apply,fockWeight_const,sectorFill_apply,PiLp.smul_apply,sectorExp_wedge_pure a u j hu]
  by_cases H:u (subsetSingles S)=0
  · simp [H]
  have hm: (subsetSingles S).card=2*j:=(hu _ H).1
  have hcard:=sectorFull_card S
  have hfree:=sectorFree_card (subsetSingles S) (sectorSingle_valid S)
  have hsub:=Finset.card_le_card (sectorFull_free S)
  have hMn:(subsetSingles S).card≤n:=by
    rw [←sectorUsed_card _ (sectorSingle_valid S)]
    simpa using Finset.card_le_univ (sectorUsedPlanes (subsetSingles S))
  have hN:n=(sectorFullPlanes S).card+2*j+((sectorFreePlanes (subsetSingles S)).card-(sectorFullPlanes S).card):=by omega
  have he:=sectorFill_weight_scalar a ha ha1 (sectorFullPlanes S).card j ((sectorFreePlanes (subsetSingles S)).card-(sectorFullPlanes S).card) n hN
  have hSc:S.card=2*j+2*(sectorFullPlanes S).card:=by omega
  rw [hSc]
  change ((fractionV a:ℂ)^(2*j+2*(sectorFullPlanes S).card))*((sectorFillWeight a (sectorFullPlanes S).card _ :ℂ)*u (subsetSingles S)) =
    ((↑((fracNormScale a)^n*sectorSingleFactor a j)):ℂ)*((a:ℂ)^(sectorFullPlanes S).card*u (subsetSingles S))
  rw [←mul_assoc,←Complex.ofReal_pow,←Complex.ofReal_mul,he]
  push_cast
  ring

end YangEvenCuts
