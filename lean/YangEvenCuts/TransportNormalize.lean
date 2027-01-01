import YangEvenCuts.TransportYSupport
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 350000
variable {n:ℕ}

noncomputable def transportNormalize (x:PlaneFock n):PlaneFock n:=((‖x‖⁻¹:ℝ):ℂ) • x

theorem transportNormalize_norm (x:PlaneFock n) (hx:0<‖x‖):‖transportNormalize x‖=1:=by
  unfold transportNormalize
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ hx.ne'

theorem transportNormalize_close (x:PlaneFock n) (hx:0<‖x‖) (hx1:‖x‖≤1):
    ‖transportNormalize x-x‖=1-‖x‖:=by
  unfold transportNormalize
  have he:((‖x‖⁻¹:ℝ):ℂ) • x-x=(((‖x‖⁻¹:ℝ):ℂ)-1) • x:=by rw [sub_smul,one_smul]
  rw [he,norm_smul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by have H:=inv_anti₀ hx hx1; norm_num at H; linarith)]
  rw [sub_mul,inv_mul_cancel₀ hx.ne',one_mul]

theorem transportNormalize_even (x:PlaneFock n) (hx:IsEvenFock x):IsEvenFock (transportNormalize x):=by
  intro S hs
  unfold transportNormalize
  rw [PiLp.smul_apply,hx S hs,smul_zero]

theorem transportNormalize_support (x:PlaneFock n) (S:Finset (Fin (2*n))) (hx:x S=0):
    transportNormalize x S=0:=by unfold transportNormalize; rw [PiLp.smul_apply,hx,smul_zero]

theorem transportWeightedSlot_smul (b:ℕ) (c:ℂ) (x:PlaneFock n):
    transportWeightedSlot b (c • x)=c • transportWeightedSlot b x:=by
  unfold transportWeightedSlot
  rw [map_smul,smul_smul,smul_smul]
  congr 1
  ring

theorem transportNormalize_volume (r s t:ℕ) (x y z:PlaneFock n)
    (hx:0<‖x‖) (hy:0<‖y‖) (hz:0<‖z‖)
    (hx1:‖x‖≤1) (hy1:‖y‖≤1) (hz1:‖z‖≤1):
    ‖transportWeightedVolume r s t x y z‖≤
      ‖transportWeightedVolume r s t (transportNormalize x) (transportNormalize y) (transportNormalize z)‖:=by
  unfold transportWeightedVolume transportNormalize
  rw [transportWeightedSlot_smul,transportWeightedSlot_smul,transportWeightedSlot_smul,transport_fullVolume_smul,
    norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  have h₁:1≤‖x‖⁻¹:=by simpa only [inv_one] using inv_anti₀ hx hx1
  have h₂:1≤‖y‖⁻¹:=by simpa only [inv_one] using inv_anti₀ hy hy1
  have h₃:1≤‖z‖⁻¹:=by simpa only [inv_one] using inv_anti₀ hz hz1
  calc
    _=1*1*1*‖fullVolume (transportWeightedSlot r x) (transportWeightedSlot s y) (transportWeightedSlot t z)‖:=by ring
    _≤_:=by gcongr

noncomputable def transportOrdinaryDegreeMean {d:ℕ} (x:Reused.Fk (Fin d)):ℝ:=
  ∑ S:Finset (Fin d),(S.card:ℝ)*‖x S‖^2

theorem transportOrdinaryDegreeMean_bound {d:ℕ} (x:Reused.Fk (Fin d)) (b:ℕ)
    (hx:∀ S:Finset (Fin d),b<S.card→x S=0):
    transportOrdinaryDegreeMean x≤(b:ℝ)*‖x‖^2:=by
  unfold transportOrdinaryDegreeMean
  rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  by_cases h:S.card≤b
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
  · rw [hx S (by omega),norm_zero,zero_pow (by decide),mul_zero,mul_zero]
end YangEvenCuts
