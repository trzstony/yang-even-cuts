import YangEvenCuts.TwoFormCreation

/-! Moving an even multiplier between slots of the actual volume.
Working first on the full Fock coefficient space avoids any arbitrary
identification of different exterior degrees. -/
namespace YangEvenCuts
open scoped BigOperators

noncomputable def fullVolume {d:ℕ} (u v w:Reused.Fk (Fin d)) : ℂ :=
  coefficientWedge (coefficientWedge (WithLp.ofLp u) (WithLp.ofLp v)) (WithLp.ofLp w) Finset.univ

theorem topCoefficient_univ {d:ℕ} (x:Form d d) :
    topCoefficient x=gradeEmbed x Finset.univ := by
  classical
  let K:DetIndex d d := ⟨Finset.univ,by simp⟩
  have h (I:DetIndex d d) : I=K := by
    apply Subtype.ext
    exact Finset.eq_univ_of_card I.val (by simpa using I.property)
  unfold topCoefficient
  rw [Finset.sum_eq_single K]
  · rw [gradeEmbed_at,dif_pos (by simp : (Finset.univ:Finset (Fin d)).card=d)]
  · intro I _ hn
    exact (hn (h I)).elim
  · simp

theorem fullVolume_grade {d k l m:ℕ} (h:k+l+m=d)
    (x:Form d k) (y:Form d l) (z:Form d m) :
    fullVolume (gradeEmbed x) (gradeEmbed y) (gradeEmbed z)=
      topCoefficient (regrade h (wedge (wedge x y) z)) := by
  unfold fullVolume
  have he : coefficientWedge (WithLp.ofLp (gradeEmbed x)) (WithLp.ofLp (gradeEmbed y))=
      WithLp.ofLp (gradeEmbed (wedge x y)) := funext (coefficientWedge_grade x y)
  rw [he,coefficientWedge_grade,topCoefficient_univ,gradeEmbed_regrade]

theorem coefficientWedge_even_comm {d k l:ℕ} (x:Form d k) (y:Form d l)
    (h:Even k) :
    coefficientWedge (WithLp.ofLp (gradeEmbed x)) (WithLp.ofLp (gradeEmbed y))=
      coefficientWedge (WithLp.ofLp (gradeEmbed y)) (WithLp.ofLp (gradeEmbed x)) := by
  have he := wedge_comm_regrade x y
  have hs : (-1:ℂ)^(k*l)=1 := by
    obtain ⟨a,ha⟩ := h
    rw [ha,← two_mul, mul_assoc,pow_mul]
    norm_num
  rw [hs,one_smul] at he
  have hh := congrArg (fun q:Form d (k+l) => gradeEmbed q) he
  rw [gradeEmbed_regrade] at hh
  funext S
  rw [coefficientWedge_grade,coefficientWedge_grade,hh]

theorem twoForm_creation_convolution {n k:ℕ} (w:Form (2*n) 2) (x:Form (2*n) k) :
    WithLp.ofLp ((star (twoFormLower w)) (gradeEmbed x))=
      coefficientWedge (WithLp.ofLp (gradeEmbed w)) (WithLp.ofLp (gradeEmbed x)) := by
  rw [twoForm_creation_grade]
  funext S
  exact (coefficientWedge_grade w x S).symm

theorem fullVolume_even_move {n k l m:ℕ} (w:Form (2*n) 2) (x:Form (2*n) k)
    (y:Form (2*n) l) (z:Form (2*n) m) :
    fullVolume ((star (twoFormLower w)) (gradeEmbed x)) (gradeEmbed y) (gradeEmbed z)=
      fullVolume (gradeEmbed x) ((star (twoFormLower w)) (gradeEmbed y)) (gradeEmbed z) := by
  unfold fullVolume
  rw [twoForm_creation_convolution,twoForm_creation_convolution,coefficientWedge_even_comm w x (by decide),
    coefficientWedge_assoc (WithLp.ofLp (gradeEmbed x)) (WithLp.ofLp (gradeEmbed w)) (WithLp.ofLp (gradeEmbed y))]

theorem fullVolume_even_move_third {n k l m:ℕ} (w:Form (2*n) 2) (x:Form (2*n) k)
    (y:Form (2*n) l) (z:Form (2*n) m) :
    fullVolume (gradeEmbed x) ((star (twoFormLower w)) (gradeEmbed y)) (gradeEmbed z)=
      fullVolume (gradeEmbed x) (gradeEmbed y) ((star (twoFormLower w)) (gradeEmbed z)) := by
  unfold fullVolume
  rw [twoForm_creation_convolution,twoForm_creation_convolution,coefficientWedge_even_comm w y (by decide)]
  rw [← coefficientWedge_assoc (WithLp.ofLp (gradeEmbed x)) (WithLp.ofLp (gradeEmbed y)) (WithLp.ofLp (gradeEmbed w)),
    coefficientWedge_assoc (coefficientWedge (WithLp.ofLp (gradeEmbed x)) (WithLp.ofLp (gradeEmbed y))) (WithLp.ofLp (gradeEmbed w))]

theorem twoForm_power_grade {n k:ℕ} (w:Form (2*n) 2) (x:Form (2*n) k) (h:ℕ) :
    ∃ v:Form (2*n) (2*h+k), ((star (twoFormLower w))^h) (gradeEmbed x)=gradeEmbed v := by
  induction h generalizing k with
  | zero => exact ⟨regrade (by omega) x,by rw [pow_zero,one_apply_eq_self,gradeEmbed_regrade]⟩
  | succ h ih =>
    rw [pow_succ,mul_apply_eq_comp,twoForm_creation_grade]
    obtain ⟨v,hv⟩ := ih (wedge w x)
    exact ⟨regrade (by omega) v,by rw [gradeEmbed_regrade,hv]⟩

theorem fullVolume_power_move {n k l m:ℕ} (w:Form (2*n) 2) (x:Form (2*n) k)
    (y:Form (2*n) l) (z:Form (2*n) m) (h:ℕ) :
    fullVolume (((star (twoFormLower w))^h) (gradeEmbed x)) (gradeEmbed y) (gradeEmbed z) =
    fullVolume (gradeEmbed x) (((star (twoFormLower w))^h) (gradeEmbed y)) (gradeEmbed z) := by
  induction h generalizing k l with
  | zero => simp [one_apply_eq_self]
  | succ h ih =>
    let T := star (twoFormLower w)
    obtain ⟨v,hv⟩ := twoForm_power_grade w x h
    have he : (T^(h+1)) (gradeEmbed x)=T (gradeEmbed v) := by
      rw [pow_succ',mul_apply_eq_comp]
      exact congrArg T hv
    change fullVolume ((T^(h+1)) (gradeEmbed x)) (gradeEmbed y) (gradeEmbed z)=
      fullVolume (gradeEmbed x) ((T^(h+1)) (gradeEmbed y)) (gradeEmbed z)
    rw [he]
    calc
      _ = fullVolume (gradeEmbed v) (T (gradeEmbed y)) (gradeEmbed z) := fullVolume_even_move w v y z
      _ = fullVolume ((T^h) (gradeEmbed x)) (gradeEmbed (wedge w y)) (gradeEmbed z) := by rw [hv,twoForm_creation_grade]
      _ = fullVolume (gradeEmbed x) ((T^h) (gradeEmbed (wedge w y))) (gradeEmbed z) := ih x (wedge w y)
      _ = _ := by rw [pow_succ,mul_apply_eq_comp,twoForm_creation_grade]

end YangEvenCuts
