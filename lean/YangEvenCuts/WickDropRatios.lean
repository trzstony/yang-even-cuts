import YangEvenCuts.WickInductionScale

namespace YangEvenCuts

noncomputable def wickDrop (B:ℝ) (J a h:ℕ) : ℝ := wickT B J (a-h)/wickT B J a

theorem wickDrop_nonneg {B:ℝ} (hB:0<B) {J:ℕ} (hJ:1≤J) (a h:ℕ) :
    0≤wickDrop B J a h:=div_nonneg (wickT_pos hB hJ _).le (wickT_pos hB hJ _).le

theorem wickDrop_zero {B:ℝ} (hB:0<B) {J:ℕ} (hJ:1≤J) (a:ℕ) :
    wickDrop B J a 0=1 := by simp [wickDrop,(wickT_pos hB hJ a).ne']

theorem wickDrop_add {B:ℝ} (hB:0<B) {J:ℕ} (hJ:1≤J) {a h k:ℕ} :
    wickDrop B J a (h+k)=wickDrop B J (a-h) k*wickDrop B J a h := by
  unfold wickDrop
  rw [Nat.sub_add_eq]
  have he:wickT B J (a-h)≠0:=(wickT_pos hB hJ _).ne'
  have ha:wickT B J a≠0:=(wickT_pos hB hJ _).ne'
  field_simp

theorem wickDrop_one_even {B:ℝ} (hB:0<B) {J:ℕ} (hJ:1≤J) {a:ℕ}
    (ha:0<a) (haJ:a≤2*J) (he:Even a) :
    wickDrop B J a 1≤3*(J:ℝ)*Real.sqrt ((J:ℝ)/B) := by
  obtain ⟨k,hk⟩:=he
  have hk0:0<k:=by omega
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk0.ne'
  have ha':a=2*(j+1):=by omega
  have hj:j+1≤J:=by omega
  rw [wickDrop,ha',show 2*(j+1)-1=2*j+1 by omega,wickT_ratio_even hB hJ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast hj) hB.le)

theorem wickDrop_one_odd {B:ℝ} (hB:0<B) {J:ℕ} (hJ:1≤J) {a:ℕ} (ha:Odd a) :
    wickDrop B J a 1=1/(3*(J:ℝ)) := by
  obtain ⟨k,hk⟩:=ha
  rw [wickDrop,hk,show 2*k+1-1=2*k by omega,wickT_ratio_odd hB hJ]

theorem wickDrop_two_bound {B:ℝ} (hB:0<B) {J:ℕ} (hJ:1≤J) {a:ℕ}
    (ha:2≤a) (haJ:a≤2*J) :
    wickDrop B J a 2≤Real.sqrt ((J:ℝ)/B) := by
  rcases Nat.even_or_odd a with he|ho
  · obtain ⟨k,hk⟩:=he
    have hk0:0<k:=by omega
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk0.ne'
    have ha':a=2*(j+1):=by omega
    have hj:j+1≤J:=by omega
    rw [wickDrop,ha',show 2*(j+1)-2=2*j by omega,(wickT_ratio_two hB hJ j).1]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast hj) hB.le)
  · obtain ⟨k,hk⟩:=ho
    have hk0:0<k:=by omega
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk0.ne'
    have ha':a=2*(j+1)+1:=by omega
    have hj:j+1≤J:=by omega
    rw [wickDrop,ha',show 2*(j+1)+1-2=2*j+1 by omega,(wickT_ratio_two hB hJ j).2]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast hj) hB.le)

end YangEvenCuts
