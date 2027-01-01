import YangEvenCuts.EnvelopeTopPairing
import YangEvenCuts.EnvelopeExactConstant
import YangEvenCuts.EnvelopeRatioBound

namespace YangEvenCuts
open scoped BigOperators

theorem fullVolume_positive_envelope {r s t:ℕ} (hr:0<r) (hs:0<s) (ht:0<t)
    (x:Form (2*(r+s+t)) (2*r)) (y:Form (2*(r+s+t)) (2*s)) (z:Form (2*(r+s+t)) (2*t)) :
    ‖volume3 x y z‖^2≤weightedEnvelope r s t*normSq x*normSq y*normSq z := by
  let a:=slotFraction (r+s+t) r
  let b:=slotFraction (r+s+t) s
  let c:=slotFraction (r+s+t) t
  let u:=fractionU a b c
  let v:=fractionU₂ a b c
  have ha:0<a:=slotFraction_pos _ _ hr (by omega)
  have hb:0<b:=slotFraction_pos _ _ hs (by omega)
  have hc:0<c:=slotFraction_pos _ _ ht (by omega)
  have hweights:=fractionWeights_exact a b c ha hb hc (slotFraction_sum r s t (by omega))
  have hu:0<u:=hweights.1
  have hv:0<v:=hweights.2.1
  have H:=constant_weight_wedge_bound u v hu hv x y (even_two_mul _) (even_two_mul _)
  have hconst:=fractionConstant_eq_envelope r s t hr hs ht
  change (dilationG u)^(2*(r+s+t))=(weightedA u v)^(4*r)*(weightedB u v)^(4*s)*weightedEnvelope r s t at hconst
  rw [show 2*(2*r)=4*r by omega,show 2*(2*s)=4*s by omega,hconst] at H
  have hp:0<(weightedA u v)^(4*r)*(weightedB u v)^(4*s):=by
    apply mul_pos
    · apply pow_pos
      exact Real.sqrt_pos.2 (div_pos (dilationG_pos _) (dilationH_pos _))
    · apply pow_pos
      exact Real.sqrt_pos.2 (div_pos (add_pos hu hv) (dilationH_pos _))
  have hnorm:normSq (wedge x y)≤weightedEnvelope r s t*normSq x*normSq y := by
    apply (mul_le_mul_iff_of_pos_left hp).mp
    calc
      _ ≤ _ := H
      _ = _ := by ring
  have hh := fullVolume_pair_bound (gradeEmbed x) (gradeEmbed y) (gradeEmbed z)
  rw [← volume3_fullVolume,wedgeFock_grade] at hh
  have hsq:=pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [mul_pow,gradeEmbed_norm,gradeEmbed_norm] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right hnorm (normSq_nonneg _))

theorem wedgeFock_gradeZero_left {d:ℕ} (x:Form d 0) (y:Reused.Fk (Fin d)) :
    wedgeFock (gradeEmbed x) y=gradeEmbed x (∅:Finset (Fin d)) • y := by
  ext S
  rw [wedgeFock_apply,Finset.sum_eq_single ∅]
  · rw [Finset.sum_eq_single S]
    · simp [wedgeKernel,shuffleSign,PiLp.smul_apply,smul_eq_mul]
    · intro J hJ hn
      simp [wedgeKernel,hn]
    · simp
  · intro I hI hn
    have hcard:I.card≠0:=fun hh=>hn (Finset.card_eq_zero.mp hh)
    simp [gradeEmbed_support x I hcard]
  · simp

theorem gradeZero_single_norm {d:ℕ} (x:Form d 0) :
    ‖gradeEmbed x (∅:Finset (Fin d))‖=‖gradeEmbed x‖ := by
  have he : ‖gradeEmbed x‖^2=‖gradeEmbed x (∅:Finset (Fin d))‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_eq_single _ ?_ ?_
    · intro I hI hn
      have hcard:I.card≠0:=fun hh=>hn (Finset.card_eq_zero.mp hh)
      simp [gradeEmbed_support x I hcard]
    · simp
  exact le_antisymm (le_of_sq_le_sq he.ge (norm_nonneg _)) (le_of_sq_le_sq he.le (norm_nonneg _))

theorem maxVolume_zero_first_le_one (s t:ℕ) :
    maximalVolumeSq (2*(0+s+t)) (2*0) (2*s) (2*t)≤1 := by
  let d:=2*(0+s+t)
  obtain ⟨p,hp,he⟩:=@maxVolume_attained d (2*0) (2*s) (2*t) (by omega) (by omega) (by omega)
  obtain ⟨hx,hy,hz⟩ : ‖p.1‖=1 ∧ ‖p.2.1‖=1 ∧ ‖p.2.2‖=1 := by simpa [gradeUnitTriples] using hp
  have hbound:=fullVolume_pair_bound (gradeEmbed (WithLp.ofLp p.1))
    (gradeEmbed (WithLp.ofLp p.2.1)) (gradeEmbed (WithLp.ofLp p.2.2))
  rw [wedgeFock_gradeZero_left,norm_smul,gradeZero_single_norm] at hbound
  have hnorm (k:ℕ) (v:HilbertForm d k) : ‖gradeEmbed (WithLp.ofLp v)‖=‖v‖ := by
    apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _)
    all_goals rw [gradeEmbed_norm,hilbertForm_normSq]
  rw [hnorm,hnorm,hnorm,hx,hy,hz,one_mul,one_mul] at hbound
  change ‖fullVolume _ _ _‖=maxVolume d (2*0) (2*s) (2*t) at he
  rw [he] at hbound
  have hnon:0≤maxVolume d (2*0) (2*s) (2*t) := maxVolume_nonneg (by omega) (by omega) (by omega)
  exact (pow_le_pow_left₀ hnon hbound 2).trans (by norm_num)

theorem maximalVolumeSq_le_weightedEnvelope (r s t:ℕ) :
    maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t)≤weightedEnvelope r s t := by
  let d:=2*(r+s+t)
  by_cases hr:0<r
  · by_cases hs:0<s
    · by_cases ht:0<t
      · obtain ⟨p,hp,he⟩:=@maxVolume_attained d (2*r) (2*s) (2*t) (by omega) (by omega) (by omega)
        obtain ⟨hx,hy,hz⟩ : ‖p.1‖=1 ∧ ‖p.2.1‖=1 ∧ ‖p.2.2‖=1 := by simpa [gradeUnitTriples] using hp
        have H:=fullVolume_positive_envelope hr hs ht (WithLp.ofLp p.1) (WithLp.ofLp p.2.1) (WithLp.ofLp p.2.2)
        rw [volume3_fullVolume,← hilbertForm_normSq,← hilbertForm_normSq,← hilbertForm_normSq,hx,hy,hz] at H
        change ‖fullVolume _ _ _‖=maxVolume d (2*r) (2*s) (2*t) at he
        rw [he] at H
        simpa [maximalVolumeSq] using H
      · have ht0:t=0:=by omega
        subst t
        simp only [Nat.cast_zero,weightedEnvelope_zero]
        unfold maximalVolumeSq
        rw [maxVolume_swap23 (by omega) (by omega) (by omega) (even_two_mul _) (even_two_mul _),
          maxVolume_swap12 (by omega) (by omega) (by omega) (even_two_mul _) (even_two_mul _)]
        convert maxVolume_zero_first_le_one r s using 1 <;> simp [maximalVolumeSq]
    · have hs0:s=0:=by omega
      subst s
      rw [weightedEnvelope_swap23]; simp only [Nat.cast_zero,weightedEnvelope_zero]
      unfold maximalVolumeSq
      rw [maxVolume_swap12 (by omega) (by omega) (by omega) (even_two_mul _) (even_two_mul _)]
      convert maxVolume_zero_first_le_one r t using 1 <;> simp [maximalVolumeSq]
  · have hr0:r=0:=by omega
    subst r
    rw [weightedEnvelope_swap12,weightedEnvelope_swap23]; simp only [Nat.cast_zero,weightedEnvelope_zero]
    exact maxVolume_zero_first_le_one s t

end YangEvenCuts
