import YangEvenCuts.VolumeMultilinear
import YangEvenCuts.HessianMaximum
import YangEvenCuts.GramRayleigh

/-! The real trilinear form for the actual complex determinant volume,
normalized at a positive maximizing triple. -/
namespace YangEvenCuts
open scoped InnerProductSpace

abbrev HilbertForm (d k:ℕ) := EuclideanSpace ℂ (DetIndex d k)

noncomputable local instance realHilbertForm (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal

theorem hilbertForm_normSq {d k:ℕ} (v:HilbertForm d k) :
    ‖v‖^2=normSq (WithLp.ofLp v) := EuclideanSpace.norm_sq_eq v

section
variable {r s t:ℕ}
local notation "X" => HilbertForm (2*(r+s+t)) (2*r)
local notation "Y" => HilbertForm (2*(r+s+t)) (2*s)
local notation "Z" => HilbertForm (2*(r+s+t)) (2*t)

noncomputable def realVolume (M:ℝ) : RealTrilinear X Y Z where
  toFun x :=
    { toFun := fun y =>
        { toFun := fun z => (volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re/M
          map_add' := by
            intro z w
            rw [WithLp.ofLp_add,volume3_add₃,Complex.add_re,add_div]
          map_smul' := by
            intro a z
            change (volume3 (WithLp.ofLp x) (WithLp.ofLp y) ((a:ℂ) • WithLp.ofLp z)).re/M =
              a*((volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re/M)
            rw [volume3_smul₃,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
            ring }
      map_add' := by
        intro y v
        ext z
        change (volume3 (WithLp.ofLp x) (WithLp.ofLp (y+v)) (WithLp.ofLp z)).re/M =
          (volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re/M+
            (volume3 (WithLp.ofLp x) (WithLp.ofLp v) (WithLp.ofLp z)).re/M
        rw [WithLp.ofLp_add,volume3_add₂,Complex.add_re,add_div]
      map_smul' := by
        intro a y
        ext z
        change (volume3 (WithLp.ofLp x) ((a:ℂ) • WithLp.ofLp y) (WithLp.ofLp z)).re/M =
          a*((volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re/M)
        rw [volume3_smul₂,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
        ring }
  map_add' := by
    intro x u
    ext y z
    change (volume3 (WithLp.ofLp (x+u)) (WithLp.ofLp y) (WithLp.ofLp z)).re/M =
      (volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re/M+
        (volume3 (WithLp.ofLp u) (WithLp.ofLp y) (WithLp.ofLp z)).re/M
    rw [WithLp.ofLp_add,volume3_add₁,Complex.add_re,add_div]
  map_smul' := by
    intro a x
    ext y z
    change (volume3 ((a:ℂ) • WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re/M =
      a*((volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re/M)
    rw [volume3_smul₁,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring

theorem realVolume_apply (M:ℝ) (x:X) (y:Y) (z:Z) :
    realVolume M x y z=(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re/M := rfl

theorem realVolume_bound (M:ℝ) (hM:0<M)
    (hmax:∀ (x:X) (y:Y) (z:Z), ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
      ‖volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)‖≤M)
    (x:X) (y:Y) (z:Z) : |realVolume M x y z|≤‖x‖*‖y‖*‖z‖ := by
  by_cases hx:x=0
  · subst x; simp
  by_cases hy:y=0
  · subst y; simp
  by_cases hz:z=0
  · subst z; simp
  let x' := ‖x‖⁻¹ • x
  let y' := ‖y‖⁻¹ • y
  let z' := ‖z‖⁻¹ • z
  have hx0 : 0<‖x‖ := norm_pos_iff.mpr hx
  have hy0 : 0<‖y‖ := norm_pos_iff.mpr hy
  have hz0 : 0<‖z‖ := norm_pos_iff.mpr hz
  have hx' : ‖x'‖=1 := by
    dsimp [x']; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hx0.le),inv_mul_cancel₀ hx0.ne']
  have hy' : ‖y'‖=1 := by
    dsimp [y']; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hy0.le),inv_mul_cancel₀ hy0.ne']
  have hz' : ‖z'‖=1 := by
    dsimp [z']; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hz0.le),inv_mul_cancel₀ hz0.ne']
  have h := hmax x' y' z' hx' hy' hz'
  have h' : |realVolume M x' y' z'|≤1 := by
    rw [realVolume_apply,abs_div,abs_of_nonneg hM.le]
    apply (div_le_iff₀ hM).mpr
    rw [one_mul]
    exact (Complex.abs_re_le_norm _).trans h
  have hx'' : ‖x‖ • x'=x := by dsimp [x']; rw [smul_smul,mul_inv_cancel₀ hx0.ne',one_smul]
  have hy'' : ‖y‖ • y'=y := by dsimp [y']; rw [smul_smul,mul_inv_cancel₀ hy0.ne',one_smul]
  have hz'' : ‖z‖ • z'=z := by dsimp [z']; rw [smul_smul,mul_inv_cancel₀ hz0.ne',one_smul]
  have he : realVolume M x y z=‖x‖*‖y‖*‖z‖*realVolume M x' y' z' := by
    calc
      _ = realVolume M (‖x‖ • x') (‖y‖ • y') (‖z‖ • z') := by rw [hx'',hy'',hz'']
      _ = _ := by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]; ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤‖x‖*‖y‖*‖z‖)]
  simpa using mul_le_mul_of_nonneg_left h' (by positivity : 0≤‖x‖*‖y‖*‖z‖)

/-- The actual volume second variation at a maximizing unit triple
whose complex volume has positive real phase. -/
theorem volume_second_variation (M:ℝ) (hM:0<M)
    (hmax:∀ (x:X) (y:Y) (z:Z), ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
      ‖volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)‖≤M)
    (x u:X) (y v:Y) (z w:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=M)
    (hu:⟪x,u⟫_ℝ=0) (hv:⟪y,v⟫_ℝ=0) (hw:⟪z,w⟫_ℝ=0) :
    realVolume M u v z+realVolume M u y w+realVolume M x v w≤
      (‖u‖^2+‖v‖^2+‖w‖^2)/2 := by
  apply maximum_second_variation (realVolume M) (realVolume_bound M hM hmax) x u y v z w hx hy hz _ hu hv hw
  rw [realVolume_apply,he,div_self hM.ne']

end
end YangEvenCuts
