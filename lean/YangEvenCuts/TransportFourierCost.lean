import YangEvenCuts.TransportFourierRepresentation
namespace YangEvenCuts
open MeasureTheory
open scoped BigOperators

-- Dual finite-spectral Fourier variation estimate. Products and restrictions
-- are exact on the finite set, without selecting Radon-Nikodym densities.
def TransportFourierCost (S:Set (ℝ × ℝ)) (f:ℝ × ℝ→ℂ) (M:ℝ):Prop :=
  0≤M ∧ ∀ (ι:Type) [Fintype ι] (C:ι→ℂ) (v:ι→ℝ × ℝ), (∀ i,v i∈S)→
    ∀ ρ:ℝ,0≤ρ→(∀ u,‖transportFunctional C v (transportCharacter u)‖≤ρ)→
      ‖transportFunctional C v f‖≤ρ*M

theorem transportCost_bound (S:Set (ℝ × ℝ)) (f:ℝ × ℝ→ℂ) (M:ℝ)
    (hf:TransportFourierCost S f M) {ι:Type} [Fintype ι] (C:ι→ℂ) (v:ι→ℝ × ℝ)
    (hv:∀ i,v i∈S) (ρ:ℝ) (hρ:0≤ρ) (h:∀ u,‖transportFunctional C v (transportCharacter u)‖≤ρ):
    ‖transportFunctional C v f‖≤ρ*M:=hf.2 ι C v hv ρ hρ h

theorem transportCost_congr {S:Set (ℝ × ℝ)} {f g:ℝ × ℝ→ℂ} {M:ℝ}
    (h:TransportFourierCost S f M) (he:∀ v∈S,f v=g v):TransportFourierCost S g M:=by
  refine ⟨h.1,?_⟩
  intro ι _ C v hv ρ hρ hc
  have eq:transportFunctional C v f=transportFunctional C v g:=by
    unfold transportFunctional
    exact Finset.sum_congr rfl (fun i _=>by rw [he _ (hv i)])
  rw [←eq]
  exact h.2 ι C v hv ρ hρ hc

theorem transportCost_mono {S:Set (ℝ × ℝ)} {f:ℝ × ℝ→ℂ} {M N:ℝ}
    (h:TransportFourierCost S f M) (hMN:M≤N):TransportFourierCost S f N:=
  ⟨h.1.trans hMN,fun ι _ C v hv ρ hρ hc=>(h.2 ι C v hv ρ hρ hc).trans (mul_le_mul_of_nonneg_left hMN hρ)⟩

theorem transportCost_restrict {S T:Set (ℝ × ℝ)} {f:ℝ × ℝ→ℂ} {M:ℝ}
    (h:TransportFourierCost S f M) (hTS:T⊆S):TransportFourierCost T f M:=
  ⟨h.1,fun ι _ C v hv ρ hρ hc=>h.2 ι C v (fun i=>hTS (hv i)) ρ hρ hc⟩

theorem transportCost_add {S:Set (ℝ × ℝ)} {f g:ℝ × ℝ→ℂ} {M N:ℝ}
    (hf:TransportFourierCost S f M) (hg:TransportFourierCost S g N):
    TransportFourierCost S (fun p=>f p+g p) (M+N):=by
  refine ⟨add_nonneg hf.1 hg.1,?_⟩
  intro ι _ C v hv ρ hρ hc
  rw [transportFunctional_add,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 ι C v hv ρ hρ hc) (hg.2 ι C v hv ρ hρ hc))

theorem transportCost_scale {S:Set (ℝ × ℝ)} {f:ℝ × ℝ→ℂ} {M:ℝ}
    (hf:TransportFourierCost S f M) (a:ℂ):TransportFourierCost S (fun p=>a*f p) (‖a‖*M):=by
  refine ⟨mul_nonneg (norm_nonneg _) hf.1,?_⟩
  intro ι _ C v hv ρ hρ hc
  rw [transportFunctional_mul_const,norm_mul,←mul_assoc,mul_comm ρ ‖a‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 ι C v hv ρ hρ hc) (norm_nonneg _)

theorem transportCost_product {S:Set (ℝ × ℝ)} {f g:ℝ × ℝ→ℂ} {M N:ℝ}
    (hf:TransportFourierCost S f M) (hg:TransportFourierCost S g N):
    TransportFourierCost S (fun p=>f p*g p) (M*N):=by
  refine ⟨mul_nonneg hf.1 hg.1,?_⟩
  intro ι _ C v hv ρ hρ hc
  let D:=fun i=>C i*f (v i)
  have he (G:ℝ × ℝ→ℂ):transportFunctional D v G=transportFunctional C v (fun p=>f p*G p):=by
    unfold transportFunctional D
    simp only [mul_assoc]
  rw [←he,←mul_assoc]
  apply hg.2 ι D v hv (ρ*M) (mul_nonneg hρ hf.1)
  intro u
  let D':=fun i=>C i*transportCharacter u (v i)
  have hf' :transportFunctional D v (transportCharacter u)=transportFunctional D' v f:=by
    unfold transportFunctional D D'
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hf']
  apply hf.2 ι D' v hv ρ hρ
  intro a
  have hh:transportFunctional D' v (transportCharacter a)=transportFunctional C v (transportCharacter (u+a)):=by
    unfold transportFunctional D'
    simp only [transportCharacter_add,mul_assoc]
  rw [hh]
  exact hc _

theorem transportCost_param {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) (g:Ω→ℂ)
    (phase:Ω→ℝ × ℝ) (hp:Measurable phase) (hg:Integrable g μ)
    (S:Set (ℝ × ℝ)) (f:ℝ × ℝ→ℂ)
    (he:∀ p∈S,f p=∫ u,g u*transportCharacter (phase u) p ∂μ):
    TransportFourierCost S f (∫ u,‖g u‖ ∂μ):=by
  refine ⟨integral_nonneg (fun _=>norm_nonneg _),?_⟩
  intro ι _ C v hv ρ hρ hc
  classical
  have hi (i:ι):Integrable (fun u=>g u*transportCharacter (phase u) (v i)) μ:=by
    apply hg.norm.mono' (hg.aestronglyMeasurable.mul ((transportCharacter_continuous (v i)).measurable.comp hp).aestronglyMeasurable)
    filter_upwards with u
    change ‖g u*transportCharacter (phase u) (v i)‖≤‖g u‖
    rw [norm_mul,transportCharacter_norm,mul_one]
  have hr:transportFunctional C v f=∫ u,g u*transportFunctional C v (transportCharacter (phase u)) ∂μ:=by
    unfold transportFunctional
    have he' (i:ι):f (v i)=∫ u,g u*transportCharacter (phase u) (v i) ∂μ:=he _ (hv i)
    simp only [he',←integral_const_mul]
    rw [←integral_finsetSum _ (fun i _=>(hi i).const_mul (C i))]
    apply integral_congr_ae
    filter_upwards with u
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  rw [hr]
  apply (norm_integral_le_integral_norm _).trans
  rw [←integral_const_mul]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ (fun _=>norm_nonneg _)
  · exact hg.norm.const_mul ρ
  · filter_upwards with u
    rw [norm_mul,mul_comm ρ]
    exact mul_le_mul_of_nonneg_left (hc (phase u)) (norm_nonneg (g u))
end YangEvenCuts
