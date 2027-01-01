import YangEvenCuts.WickEvenNumeric

namespace YangEvenCuts

theorem wickEven_scalar_contradiction {q j:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (hj:j≤wickJ q) (μ u:ℝ) (hμ:0≤μ) (hμ2:μ≤2)
    (hu:wickTau q μ<u)
    (h:u*(1-(q:ℝ)^(-(2/5:ℝ)))^2≤
       (1+(q:ℝ)^(-(2/5:ℝ)))*((μ+21*(q:ℝ)^(-(1/6:ℝ)))/u+
          (q:ℝ)^(-(1/25:ℝ))+(j:ℝ)*(q:ℝ)^(-(2/5:ℝ)))) : False := by
  let x:ℝ:=q
  let ε:=x^(-(2/5:ℝ))
  let δ:=x^(-(1/6:ℝ))
  let η:=x^(-(1/25:ℝ))
  let ζ:=x^(-(1/100:ℝ))
  have hx:1≤x:=by dsimp [x]; exact_mod_cast (show 1≤q by omega)
  have hx0:0<x:=by positivity
  have hp (a b:ℝ) (h:a≤b):x^a≤x^b:=Real.rpow_le_rpow_of_exponent_le hx h
  have hη:0<η:=by unfold η; positivity
  have hε:0≤ε:=by unfold ε; positivity
  have hδ:0≤δ:=by unfold δ; positivity
  have hζ:0<ζ:=by unfold ζ; positivity
  have hεδ:ε≤η:=hp _ _ (by norm_num)
  have hδη:δ≤η:=hp _ _ (by norm_num)
  have hbig:600002≤x^(1/1000:ℝ):=hlarge
  have hηsmall: η≤1/1000:=by
    have hp':1000≤x^(1/25:ℝ):=by linarith [hp (1/1000) (1/25) (by norm_num)]
    unfold η
    rw [Real.rpow_neg hx0.le]
    simpa only [one_div] using (inv_le_inv₀ (by positivity : 0<x^(1/25:ℝ)) (by norm_num : (0:ℝ)<1000)).mpr hp'
  have hjη:(j:ℝ)*ε≤η:=by
    have hjr:(j:ℝ)≤x^(1/1000:ℝ):=(by exact_mod_cast hj : (j:ℝ)≤(wickJ q:ℝ)).trans (Nat.floor_le (by positivity))
    calc
      _ ≤ x^(1/1000:ℝ)*ε:=mul_le_mul_of_nonneg_right hjr hε
      _ = x^(1/1000-2/5:ℝ):=by unfold ε; rw [←Real.rpow_add hx0]; congr 1 <;> ring
      _ ≤ _:=hp _ _ (by norm_num)
  have hmin:u>1/2:=by
    unfold wickTau at hu
    linarith [le_max_left (1/2:ℝ) (max (Real.sqrt μ) μ)]
  have hu0:0<u:=by linarith
  have hτ:Real.sqrt μ+ζ<u:=by
    unfold wickTau at hu
    linarith [le_trans (le_max_left (Real.sqrt μ) μ) (le_max_right (1/2:ℝ) (max (Real.sqrt μ) μ))]
  change u*(1-ε)^2≤(1+ε)*((μ+21*δ)/u+η+(j:ℝ)*ε) at h
  have hfrac:(μ+21*δ)/u≤5:=by
    apply (div_le_iff₀ hu0).mpr
    linarith
  have hR:0≤(μ+21*δ)/u+η+(j:ℝ)*ε:=by positivity
  have hup:(1+ε)*((μ+21*δ)/u+η+(j:ℝ)*ε)≤6:=by
    have hsum:(μ+21*δ)/u+η+(j:ℝ)*ε≤(5+2/1000:ℝ):=by linarith
    have H:=mul_le_mul (show 1+ε≤1+1/1000 by linarith) hsum hR (by norm_num)
    linarith
  have hcoef:(9/10:ℝ)≤(1-ε)^2:=by nlinarith [sq_nonneg ε]
  have hub:u≤7:=by
    have hh:=mul_le_mul_of_nonneg_left hcoef hu0.le
    linarith [h.trans hup]
  have hh:=mul_le_mul_of_nonneg_right h hu0.le
  have hh':u^2*(1-ε)^2≤(1+ε)*(μ+21*δ+u*(η+(j:ℝ)*ε)):=by
    have he:((μ+21*δ)/u+η+(j:ℝ)*ε)*u=μ+21*δ+u*(η+(j:ℝ)*ε):=by field_simp; ring
    calc
      _ = (u*(1-ε)^2)*u:=by ring
      _ ≤ _:=hh
      _ = _:=by rw [mul_assoc,he]
  have hsmall: (1+ε)*(μ+21*δ+u*(η+(j:ℝ)*ε))≤μ+40*η:=by
    have hsum:μ+21*δ+u*(η+(j:ℝ)*ε)≤μ+35*η:=by
      have hmul:=mul_le_mul hub (show η+(j:ℝ)*ε≤2*η by linarith) (by positivity) (by norm_num : (0:ℝ)≤7)
      linarith
    have hnon:0≤μ+21*δ+u*(η+(j:ℝ)*ε):=by positivity
    have H:=mul_le_mul (show 1+ε≤1+η by linarith) hsum hnon (by positivity)
    have hμη:=mul_le_mul_of_nonneg_right hμ2 hη.le
    have hηη:=mul_le_mul_of_nonneg_right hηsmall hη.le
    nlinarith only [H,hμη,hηη]
  have hUb:u^2≤49:=by nlinarith [mul_nonneg (sub_nonneg.mpr hub) (show 0≤7+u by linarith)]
  have hE:u^2*ε≤49*η:=mul_le_mul hUb hεδ hε (by norm_num)
  have hfinal:u^2≤μ+138*η:=by
    have hnon:0≤u^2*ε^2:=by positivity
    nlinarith only [hh'.trans hsmall,hE,hnon]
  have hζ2:ζ^2=x^(-(2/100:ℝ)):=by unfold ζ; rw [pow_two,←Real.rpow_add hx0]; congr 1 <;> ring
  have hs:138*η<ζ^2:=by
    have hbig':138<x^(2/100:ℝ):=by linarith [hp (1/1000) (2/100) (by norm_num)]
    have H:=mul_lt_mul_of_pos_right hbig' hη
    unfold η at H
    rw [←Real.rpow_add hx0] at H
    rw [hζ2]
    exact H.trans_eq (by congr 1; ring)
  have hsq:μ+ζ^2<u^2:=by
    have hμs:(Real.sqrt μ)^2=μ:=Real.sq_sqrt hμ
    have hh:=pow_lt_pow_left₀ hτ (by positivity) (by norm_num : 2≠0)
    nlinarith [mul_nonneg (Real.sqrt_nonneg μ) hζ.le]
  linarith

end YangEvenCuts
