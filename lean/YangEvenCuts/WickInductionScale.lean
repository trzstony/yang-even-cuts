import YangEvenCuts.WickBaseScale

namespace YangEvenCuts

noncomputable def wickEvenT (B:ℝ) (j:ℕ) : ℝ := Real.sqrt (B^j/(j.factorial:ℝ))
noncomputable def wickT (B:ℝ) (J a:ℕ) : ℝ :=
  if a%2=0 then wickEvenT B (a/2) else 3*(J:ℝ)*wickEvenT B (a/2)

theorem wickT_even (B:ℝ) (J j:ℕ) : wickT B J (2*j)=wickEvenT B j := by
  unfold wickT
  rw [if_pos (by omega : 2*j%2=0),show 2*j/2=j by omega]

theorem wickT_odd (B:ℝ) (J j:ℕ) : wickT B J (2*j+1)=3*(J:ℝ)*wickEvenT B j := by
  unfold wickT
  rw [if_neg (by omega : ¬(2*j+1)%2=0),show (2*j+1)/2=j by omega]

theorem wickEvenT_zero (B:ℝ) : wickEvenT B 0=1 := by simp [wickEvenT]
theorem wickT_zero (B:ℝ) (J:ℕ) : wickT B J 0=1 := by simp [wickT,wickEvenT]
theorem wickT_one (B:ℝ) (J:ℕ) : wickT B J 1=3*(J:ℝ) := by simp [wickT,wickEvenT]
theorem wickT_two (B:ℝ) (J:ℕ) : wickT B J 2=Real.sqrt B := by simp [wickT,wickEvenT]

theorem wickEvenT_pos {B:ℝ} (hB:0<B) (j:ℕ) : 0<wickEvenT B j := by
  unfold wickEvenT
  exact Real.sqrt_pos.2 (div_pos (pow_pos hB _) (by exact_mod_cast Nat.factorial_pos j))

theorem wickT_pos {B:ℝ} (hB:0<B) {J:ℕ} (hJ:1≤J) (a:ℕ) : 0<wickT B J a := by
  unfold wickT
  split_ifs
  · exact wickEvenT_pos hB _
  · have hJ':0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
    exact mul_pos (by positivity) (wickEvenT_pos hB _)

theorem wickEvenT_ge_one {B:ℝ} (hB:0≤B) {j:ℕ} (hj:(j:ℝ)≤B) : 1≤wickEvenT B j := by
  unfold wickEvenT
  have hf:0<(j.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos j
  have hfac:(j.factorial:ℝ)≤B^j:=by
    calc
      _ ≤ (j:ℝ)^j:=by exact_mod_cast Nat.factorial_le_pow j
      _ ≤ _:=pow_le_pow_left₀ (by positivity) hj _
  rw [←Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  exact (le_div_iff₀ hf).mpr (by simpa using hfac)

theorem wickT_ge_one {B:ℝ} {J a:ℕ} (hB:(J:ℝ)≤B) (hJ:1≤J) (ha:a≤2*J) : 1≤wickT B J a := by
  have hB0:0≤B:=(Nat.cast_nonneg J).trans hB
  have hj:(a/2:ℕ)≤J:=by omega
  have ht:=wickEvenT_ge_one hB0 ((Nat.cast_le.mpr hj).trans hB)
  unfold wickT
  split_ifs
  · exact ht
  · have hJ':1≤(J:ℝ):=by exact_mod_cast hJ
    calc
      1 ≤ 3*(J:ℝ):=by linarith
      _ ≤ 3*(J:ℝ)*wickEvenT B (a/2):=le_mul_of_one_le_right (by positivity) ht

theorem wickEvenT_succ {B:ℝ} (hB:0<B) (j:ℕ) :
    wickEvenT B (j+1)=wickEvenT B j*Real.sqrt (B/(j+1:ℕ)) := by
  unfold wickEvenT
  rw [←Real.sqrt_mul (by positivity)]
  congr 1
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
  have hn:(j.factorial:ℝ)≠0:=by exact_mod_cast (Nat.factorial_ne_zero j)
  have hj:((j+1:ℕ):ℝ)≠0:=by positivity
  field_simp

theorem wickT_ratio_even {B:ℝ} (hB:0<B) {J:ℕ} (hJ:1≤J) (j:ℕ) :
    wickT B J (2*j+1)/wickT B J (2*(j+1))=3*(J:ℝ)*Real.sqrt ((j+1:ℕ)/B) := by
  rw [wickT_odd,wickT_even,wickEvenT_succ hB]
  have he:wickEvenT B j≠0:=(wickEvenT_pos hB j).ne'
  have hs:0<Real.sqrt (B/(j+1:ℕ)):=Real.sqrt_pos.2 (by positivity)
  have hh:Real.sqrt ((j+1:ℕ)/B)= (Real.sqrt (B/(j+1:ℕ)))⁻¹:=by
    rw [←Real.sqrt_inv,inv_div]
  rw [hh]
  field_simp

theorem wickT_ratio_odd {B:ℝ} (hB:0<B) {J:ℕ} (hJ:1≤J) (j:ℕ) :
    wickT B J (2*j)/wickT B J (2*j+1)=1/(3*(J:ℝ)) := by
  rw [wickT_even,wickT_odd]
  have hJ':0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
  have he:wickEvenT B j≠0:=(wickEvenT_pos hB j).ne'
  field_simp

theorem wickT_ratio_two {B:ℝ} (hB:0<B) {J:ℕ} (hJ:1≤J) (j:ℕ) :
    wickT B J (2*j)/wickT B J (2*(j+1))=Real.sqrt ((j+1:ℕ)/B) ∧
    wickT B J (2*j+1)/wickT B J (2*(j+1)+1)=Real.sqrt ((j+1:ℕ)/B) := by
  have hh:Real.sqrt ((j+1:ℕ)/B)= (Real.sqrt (B/(j+1:ℕ)))⁻¹:=by rw [←Real.sqrt_inv,inv_div]
  have he:wickEvenT B j≠0:=(wickEvenT_pos hB j).ne'
  have hs:0<Real.sqrt (B/(j+1:ℕ)):=Real.sqrt_pos.2 (by positivity)
  have hJ':0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
  constructor
  · rw [wickT_even,wickT_even,wickEvenT_succ hB,hh]
    field_simp
  · rw [wickT_odd,wickT_odd,wickEvenT_succ hB,hh]
    field_simp

end YangEvenCuts
