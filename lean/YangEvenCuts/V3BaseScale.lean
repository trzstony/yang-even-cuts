import YangEvenCuts.V3BaseAggregate
import YangEvenCuts.WickBaseScale
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

noncomputable def v3BaseError (p q:ℝ) : ℝ := Real.sqrt q*p^(-(1/6:ℝ))

theorem v3BaseError_nonneg (p q:ℝ) (hp:0≤p) : 0≤v3BaseError p q:=by unfold v3BaseError; positivity
theorem v3BaseError_sq {p q:ℝ} (hp:0<p) (hq:0≤q):
    (v3BaseError p q)^2=q*p^(-(1/3:ℝ)):=by
  unfold v3BaseError
  rw [mul_pow,Real.sq_sqrt hq,←Real.rpow_natCast,←Real.rpow_mul hp.le]
  norm_num

theorem v3Base_pair_square (p q S μ D:ℝ) (hp:1≤p) (hq:1≤q)
    (hS₁:q/4≤S) (hS₂:S≤q/2) (hμ:0≤μ) (hμ₂:μ≤2)
    (hD:0≤D) (hDq:D≤v3BaseError p q/100):
    (Real.sqrt (S*μ)+D)^2≤S*(μ+p^(-(1/6:ℝ))) := by
  let e:=p^(-(1/6:ℝ))
  have he:0≤e:=by positivity
  have he1:e≤1:=by
    unfold e
    rw [←Real.rpow_zero p]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hS:0≤S:=by linarith
  have hμq:S*μ≤q:=by nlinarith [mul_le_mul_of_nonneg_left hμ₂ hS]
  have hc:Real.sqrt (S*μ)≤Real.sqrt q:=Real.sqrt_le_sqrt hμq
  have hD':D≤Real.sqrt q*e/100:=hDq
  have hroot:=Real.sq_sqrt (by linarith : 0≤q)
  have he2:e^2≤e:=by nlinarith
  have hcross:2*Real.sqrt (S*μ)*D≤q*e/50:=by
    calc
      _≤2*Real.sqrt q*(Real.sqrt q*e/100):=by gcongr
      _=q*e/50:=by nlinarith only [congrArg (fun x:ℝ=>x*e) hroot]
  have hsq:D^2≤q*e/10000:=by
    calc
      _≤(Real.sqrt q*e/100)^2:=pow_le_pow_left₀ hD hD' 2
      _=q*e^2/10000:=by rw [div_pow,mul_pow,hroot]; norm_num
      _≤_:=by gcongr
  have hse:q*e/4≤S*e:=by nlinarith [mul_le_mul_of_nonneg_right hS₁ he]
  change (Real.sqrt (S*μ)+D)^2≤S*(μ+e)
  rw [add_sq,Real.sq_sqrt (by positivity)]
  nlinarith [show 0≤q*e by positivity]

theorem v3Base_pair_leading {n:ℕ} (p q J m j:ℕ) (hp:1≤p) (hq:1≤q) (b α S μ:ℝ)
    (hα:0<α) (hS₁:(q:ℝ)/4≤S) (hS₂:S≤q/2) (hμ:0≤μ) (hμ₂:μ≤2)
    (hD:4*(p:ℝ)^(1/14:ℝ)/α≤v3BaseError p q/100)
    (w₀:Form (2*n) 2) (hw:IsUnit w₀)
    (ξ:PlaneFock n) (hξ:V3TestClass p q J m j (wickPhysicalTests b α S μ w₀) ξ):
    ‖twoFormLower w₀ ξ‖^2+‖star (twoFormLower w₀) ξ‖^2≤2*S*(μ+(p:ℝ)^(-(1/6:ℝ))) := by
  have h:=v3Class_pair_rms p q J m j hp b α S μ hα w₀ ξ hξ w₀ hw _ (Real.sqrt_nonneg _) (Or.inl ⟨rfl,rfl⟩)
  have hh:=v3Base_pair_square p q S μ _ (by exact_mod_cast hp) (by exact_mod_cast hq) hS₁ hS₂ hμ hμ₂ (by positivity) hD
  have h₁:=pow_le_pow_left₀ (norm_nonneg _) h.1 2
  have h₂:=pow_le_pow_left₀ (norm_nonneg _) h.2 2
  nlinarith only [hh,h₁,h₂]

theorem v3Base_slack (p q S μ:ℝ) (hp:(2:ℝ)^100≤p) (hq:1≤q)
    (hS:q/4≤S):
    2*S*(μ+p^(-(1/6:ℝ)))+(v3BaseError p q)^2≤2*S*wickTau p μ := by
  have hp1:1≤p:=(by norm_num : (1:ℝ)≤2^100).trans hp
  have hp0:0<p:=by linarith
  have hS0:0≤S:=by linarith
  have hx:(2:ℝ)≤p^(1/100:ℝ):=by
    have hh:=Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^100) hp (by norm_num : 0≤(1/100:ℝ))
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0≤(2:ℝ))] at hh
    norm_num at hh
    exact hh
  have h4:4≤p^(2/100:ℝ):=by
    have h:(2:ℝ)^2≤(p^(1/100:ℝ))^2:=pow_le_pow_left₀ (by norm_num) hx 2
    have he:(p^(1/100:ℝ))^2=p^(2/100:ℝ):=by rw [←Real.rpow_natCast,←Real.rpow_mul hp0.le]; norm_num
    rw [he] at h
    norm_num at h ⊢
    exact h
  have ha:2≤p^(1/6-1/100:ℝ):=hx.trans (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))
  have hb:4≤p^(1/3-1/100:ℝ):=h4.trans (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))
  have ha' :2*p^(-(1/6:ℝ))≤p^(-(1/100:ℝ)):=by
    have hh:=mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hp0.le (-(1/6:ℝ)))
    rw [←Real.rpow_add hp0] at hh
    convert hh using 2 <;> ring
  have hb' :4*p^(-(1/3:ℝ))≤p^(-(1/100:ℝ)):=by
    have hh:=mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp0.le (-(1/3:ℝ)))
    rw [←Real.rpow_add hp0] at hh
    convert hh using 2 <;> ring
  rw [v3BaseError_sq hp0 (by linarith)]
  have hs:=mul_le_mul_of_nonneg_left ha' hS0
  have hs':q*p^(-(1/3:ℝ))≤S*p^(-(1/100:ℝ)):=by
    calc
      _≤(4*S)*p^(-(1/3:ℝ)):=by gcongr; linarith
      _=S*(4*p^(-(1/3:ℝ))):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hb' hS0
  have hμ:μ≤max (1/2) (max (Real.sqrt μ) μ):=(le_max_right _ _).trans (le_max_right _ _)
  have hμ':2*S*μ≤2*S*(max (1/2) (max (Real.sqrt μ) μ)):=by gcongr
  unfold wickTau
  nlinarith only [hs,hs',hμ']

end YangEvenCuts
