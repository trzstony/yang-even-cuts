import YangEvenCuts.TransportSteinPushforward
import YangEvenCuts.TransportGaussianDerivative
import YangEvenCuts.TransportGaussianMinScale
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
set_option maxHeartbeats 500000
theorem transportGaussian_marginal_first (a b c:ℝ):
    (transportNormalProd.map (fun p=>(transportTriangular a b c p).1))=gaussianReal 0 ⟨a^2,sq_nonneg _⟩:=by
  rw [show (fun p=>(transportTriangular a b c p).1)=(fun p:ℝ×ℝ=>a*p.1) by funext p; simp]
  unfold transportNormalProd
  rw [show (fun p:ℝ×ℝ=>a*p.1)=(fun x:ℝ=>a*x) ∘ Prod.fst by rfl,
      ←Measure.map_map (by fun_prop) measurable_fst,Measure.map_fst_prod]
  simp [gaussianReal_map_const_mul]
  congr 1

theorem transportGaussian_marginal_second (a b c:ℝ):
    (transportNormalProd.map (fun p=>(transportTriangular a b c p).2))=gaussianReal 0 ⟨b^2+c^2,by positivity⟩:=by
  have hm:Measurable (fun p=>(transportTriangular a b c p).2):=
    (continuous_snd.comp (transportTriangular a b c).continuous).measurable
  haveI:IsProbabilityMeasure (transportNormalProd.map (fun p=>(transportTriangular a b c p).2)):=(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let V:NNReal:=⟨b^2+c^2,by positivity⟩
  change _=gaussianReal 0 V
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real,charFun_gaussianReal,integral_map hm.aemeasurable (by fun_prop)]
  have he:(fun p:ℝ×ℝ=>Complex.exp ((t:ℂ)*((transportTriangular a b c p).2:ℂ)*Complex.I))=
      (fun p=>transportCharacter (transportTriangular a b c p) (0,t)):=by
    funext p
    unfold transportCharacter
    congr 1
    push_cast
    ring
  rw [he,←integral_map (transportTriangular a b c).continuous.measurable.aemeasurable (transportCharacter_continuous (0,t)).aestronglyMeasurable,
    ←transportGaussianMeasure_map,transportGaussian_character]
  simp only [Complex.ofReal_exp,Complex.ofReal_zero,mul_zero,zero_mul,zero_add,zero_sub,NNReal.coe_mk]
  congr 1
  have hVcoe:(V:ℝ)=b^2+c^2:=rfl
  rw [hVcoe]
  push_cast
  ring

theorem transport_heat_gaussian_symbol (R S ρ z:ℝ) (hR:0≤R) (hS:0≤S) (p:ℝ×ℝ):
    transportHeatSymbol R S (ρ*Real.sqrt R*Real.sqrt S) z p=
      transportGaussianSymbol (z*Real.sqrt R) (z*Real.sqrt S) ρ p:=by
  unfold transportHeatSymbol transportCovQuadratic transportGaussianSymbol
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  have hr:((Real.sqrt R:ℝ):ℂ)^2=(R:ℂ):=by exact_mod_cast Real.sq_sqrt hR
  have hs:((Real.sqrt S:ℝ):ℂ)^2=(S:ℂ):=by exact_mod_cast Real.sq_sqrt hS
  ring_nf at *
  rw [hr,hs]
  ring

theorem transport_gaussian_tail_upper (V:NNReal) (hV:0<V) (u:ℝ) (hu:0≤u):
    (gaussianReal 0 V).real {x:ℝ|u≤x}≤Real.exp (-u^2/(2*(V:ℝ))):=by
  have hV':0<(V:ℝ):=hV
  have h:=measure_ge_le_exp_mul_mgf (X:=fun x:ℝ=>x) (μ:=gaussianReal 0 V)
    u (div_nonneg hu hV'.le) (integrable_exp_mul_gaussianReal (μ:=0) (v:=V) (u/(V:ℝ)))
  rw [mgf_fun_id_gaussianReal] at h
  simp only [zero_mul,zero_add] at h
  rw [←Real.exp_add] at h
  convert h using 1
  congr 1
  field_simp
  <;> ring

theorem transport_gaussian_tail_lower (V:NNReal) (hV:0<V) (u:ℝ) (hu:0≤u):
    (gaussianReal 0 V).real {x:ℝ|x≤ -u}≤Real.exp (-u^2/(2*(V:ℝ))):=by
  have hV':0<(V:ℝ):=hV
  have h:=measure_le_le_exp_mul_mgf (X:=fun x:ℝ=>x) (μ:=gaussianReal 0 V)
    (-u) (neg_nonpos.mpr (div_nonneg hu hV'.le)) (integrable_exp_mul_gaussianReal (μ:=0) (v:=V) (-(u/(V:ℝ))))
  rw [mgf_fun_id_gaussianReal] at h
  simp only [zero_mul,zero_add] at h
  rw [←Real.exp_add] at h
  convert h using 1
  congr 1
  field_simp
  <;> ring
end YangEvenCuts
