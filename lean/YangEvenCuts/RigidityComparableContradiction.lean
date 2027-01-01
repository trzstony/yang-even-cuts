import YangEvenCuts.RigidityComparableAssembly
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityComparable_scalar_contradiction (r s t δ γ h1 h2 h3 ρ e:ℝ)
    (hr:0<r) (hrs:r≤s) (hst:s≤t) (hδ:0<δ) (hδ1:δ≤1) (hrel:δ*s≤r)
    (hγ:0≤γ) (hγ1:γ<1)
    (hh1:0≤h1) (hh2:0≤h2) (hh3:0≤h3)
    (hρ:1≤ρ) (hρ2:ρ≤2) (he:0≤e)
    (hsmall:let β:=(1-γ)*δ/16; h1≤β/32∧h2≤β/32∧h3≤β/32∧e≤β/16)
    (hpos:0<h1^2+h2^2+h3^2)
    (H:ρ≤Real.sqrt (1-h1^2)*Real.sqrt (1-h2^2)*Real.sqrt (1-h3^2)+
      (rigidityA r s t+e)*h1*h2+(rigidityA s t r+e)*h2*h3+
      (γ*rigidityA r t s+e)*h1*h3+ρ*h1*h2*h3):False:=by
  let β:ℝ:=(1-γ)*δ/16
  let S:=h1^2+h2^2+h3^2
  have hβ:0<β:=by unfold β; positivity [sub_pos.mpr hγ1]
  have hβ1:β≤1:=by unfold β; nlinarith [mul_nonneg hγ (sub_nonneg.mpr hδ1)]
  have hsmall1:h1≤β/32∧h2≤β/32∧h3≤β/32∧e≤β/16:=hsmall
  obtain ⟨h1s,h2s,h3s,hes⟩:=hsmall1
  have h1u:h1≤1:=by linarith
  have h2u:h2≤1:=by linarith
  have h3u:h3≤1:=by linarith
  have P:=rigidityComparable_product h1 h2 h3 hh1 hh2 hh3 h1u h2u h3u
  change _≤1-S/2+S^2/4 at P
  have A:=rigidity_comparable_gap r s t δ γ h1 h2 h3 hr hrs hst hδ hδ1 hrel hγ hγ1 hh1 hh2 hh3
  change _≤(1-β)*S at A
  have Hpair:h1*h2+h2*h3+h1*h3≤S:=by unfold S; nlinarith [sq_nonneg (h1-h2),sq_nonneg (h2-h3),sq_nonneg (h1-h3)]
  have HS:S≤β/16:=by
    have H1:h1^2≤(β/32)^2:=pow_le_pow_left₀ hh1 h1s 2
    have H2:h2^2≤(β/32)^2:=pow_le_pow_left₀ hh2 h2s 2
    have H3:h3^2≤(β/32)^2:=pow_le_pow_left₀ hh3 h3s 2
    unfold S
    nlinarith only [H1,H2,H3,mul_nonneg hβ.le (sub_nonneg.mpr hβ1)]
  have hS0:0≤S:=by unfold S; positivity
  have hSpos:0<S:=hpos
  have Hquad:S^2/4≤β*S/64:=by nlinarith only [mul_le_mul_of_nonneg_right HS hS0]
  have Herr:e*(h1*h2+h2*h3+h1*h3)≤β*S/16:=by
    have H:= (mul_le_mul_of_nonneg_left Hpair he).trans (mul_le_mul_of_nonneg_right hes hS0)
    nlinarith only [H]
  have Hcub:ρ*h1*h2*h3≤β*S/32:=by
    have H1:h1*h2≤S/2:=by unfold S; nlinarith [sq_nonneg (h1-h2),sq_nonneg h3]
    have H2:ρ*h3≤2*(β/32):=mul_le_mul hρ2 h3s hh3 (by norm_num)
    have H3:=mul_le_mul H2 H1 (mul_nonneg hh1 hh2) (by positivity :0≤2*(β/32))
    nlinarith only [H3]
  have Hbad:ρ≤1-(β:ℝ)*S/2+β*S/64+β*S/16+β*S/32:=by
    nlinarith only [H,P,A,Hquad,Herr,Hcub]
  have Hstrict:0<β*S:=mul_pos hβ hSpos
  linarith only [Hbad,Hstrict,hρ]

theorem rigidityComparable_no_offpaired (r s t:ℕ) (hn:n=r+s+t) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (δ γ e ρ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (hrel:δ*(s:ℝ)≤r)
    (hγ:0≤γ) (hγ1:γ<1) (he:0≤e) (hρ:1≤ρ) (hρ2:ρ≤2)
    (P1 P2 P3 E1 E2 E3:PlaneFock n)
    (hp1:sectorPairedSupport r P1) (hp2:sectorPairedSupport s P2) (hp3:sectorPairedSupport t P3)
    (he1:sectorGradeSupport r E1) (he2:sectorGradeSupport s E2) (he3:sectorGradeSupport t E3)
    (ho1:∀ I:Finset (Fin n),E1 (pairCoords I)=0)
    (ho2:∀ I:Finset (Fin n),E2 (pairCoords I)=0)
    (ho3:∀ I:Finset (Fin n),E3 (pairCoords I)=0)
    (hn1:‖P1‖^2+‖E1‖^2=1) (hn2:‖P2‖^2+‖E2‖^2=1) (hn3:‖P3‖^2+‖E3‖^2=1)
    (hsmall:let β:=(1-γ)*δ/16; ‖E1‖≤β/32∧‖E2‖≤β/32∧‖E3‖≤β/32∧e≤β/16)
    (hmax:‖fullVolume (P1+E1) (P2+E2) (P3+E3)‖=ρ*Real.sqrt (yang r s t))
    (hρmax:maxVolume (2*n) (2*r) (2*s) (2*t)=ρ*Real.sqrt (yang r s t))
    (h12:‖fullVolume E1 E2 P3‖≤Real.sqrt (yang r s t)*(rigidityA r s t+e)*‖E1‖*‖E2‖)
    (h23:‖fullVolume P1 E2 E3‖≤Real.sqrt (yang r s t)*(rigidityA s t r+e)*‖E2‖*‖E3‖)
    (h13:‖fullVolume E1 P2 E3‖≤Real.sqrt (yang r s t)*(γ*rigidityA r t s+e)*‖E1‖*‖E3‖):
    E1=0∧E2=0∧E3=0:=by
  let D:=Real.sqrt (yang r s t)
  have hD:0<D:=Real.sqrt_pos.mpr (yang_pos _ _ _)
  have Hpp:=sector_paired_arbitrary r s t hn P1 P2 hp1 (sectorPairedSupport_grade s P2 hp2)
  have Hpp':‖wedgeFock P1 P2‖≤D*‖P1‖*‖P2‖:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,show D^2=yang r s t from Real.sq_sqrt (yang_pos _ _ _).le]
    exact Hpp
  have H0:‖fullVolume P1 P2 P3‖≤D*‖P1‖*‖P2‖*‖P3‖:=(fullVolume_pair_bound _ _ _).trans (mul_le_mul_of_nonneg_right Hpp' (norm_nonneg _))
  have H3:=rigidityActual_bound r s t hn E1 E2 E3 he1 he2 he3
  rw [hρmax] at H3
  have HM:ρ*D≤‖fullVolume P1 P2 P3‖+‖fullVolume E1 E2 P3‖+‖fullVolume E1 P2 E3‖+‖fullVolume P1 E2 E3‖+‖fullVolume E1 E2 E3‖:=by
    rw [←hmax,rigidityVolume_expand r s t P1 P2 P3 E1 E2 E3 hp1 hp2 hp3 he1 he2 he3 ho1 ho2 ho3]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))) (le_refl _))) (le_refl _))
  have HP:‖P1‖=Real.sqrt (1-‖E1‖^2):=by rw [show 1-‖E1‖^2=‖P1‖^2 by linarith,Real.sqrt_sq (norm_nonneg _)]
  have HP2:‖P2‖=Real.sqrt (1-‖E2‖^2):=by rw [show 1-‖E2‖^2=‖P2‖^2 by linarith,Real.sqrt_sq (norm_nonneg _)]
  have HP3:‖P3‖=Real.sqrt (1-‖E3‖^2):=by rw [show 1-‖E3‖^2=‖P3‖^2 by linarith,Real.sqrt_sq (norm_nonneg _)]
  rw [HP,HP2,HP3] at H0
  have H:=HM.trans (add_le_add (add_le_add (add_le_add (add_le_add H0 h12) h13) h23) H3)
  have HH:ρ≤Real.sqrt (1-‖E1‖^2)*Real.sqrt (1-‖E2‖^2)*Real.sqrt (1-‖E3‖^2)+
      (rigidityA r s t+e)*‖E1‖*‖E2‖+(rigidityA s t r+e)*‖E2‖*‖E3‖+
      (γ*rigidityA r t s+e)*‖E1‖*‖E3‖+ρ*‖E1‖*‖E2‖*‖E3‖:=by
    apply le_of_mul_le_mul_left _ hD
    convert H using 1 <;> ring
  have Hpos:¬0<‖E1‖^2+‖E2‖^2+‖E3‖^2:=fun Hpos=>rigidityComparable_scalar_contradiction r s t δ γ ‖E1‖ ‖E2‖ ‖E3‖ ρ e
    (by exact_mod_cast hr) (by exact_mod_cast hrs) (by exact_mod_cast hst) hδ hδ1 hrel hγ hγ1 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hρ hρ2 he hsmall Hpos HH
  push_neg at Hpos
  exact ⟨norm_eq_zero.mp (by nlinarith [sq_nonneg ‖E2‖,sq_nonneg ‖E3‖]),norm_eq_zero.mp (by nlinarith [sq_nonneg ‖E1‖,sq_nonneg ‖E3‖]),norm_eq_zero.mp (by nlinarith [sq_nonneg ‖E1‖,sq_nonneg ‖E2‖])⟩

end YangEvenCuts
