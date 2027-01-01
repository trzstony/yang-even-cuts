import YangEvenCuts.TransportMultiTail
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 400000

def transportCenterEmbedding (r s:ℕ): (ℕ×ℕ) ↪ (ℤ×ℤ) where
  toFun p:=((p.1:ℤ)-(r:ℤ),(p.2:ℤ)-(s:ℤ))
  inj' := by
    intro p q he
    apply Prod.ext
    · have h:=congrArg Prod.fst he
      dsimp only at h
      exact_mod_cast (show (p.1:ℤ)=(q.1:ℤ) by omega)
    · have h:=congrArg Prod.snd he
      dsimp only at h
      exact_mod_cast (show (p.2:ℤ)=(q.2:ℤ) by omega)

def transportCenteredTriangle (r s t:ℕ):Finset (ℤ×ℤ):=
  (transportMultiTriangle (r+s+t)).map (transportCenterEmbedding r s)

def transportCentersToNat (r s t:ℕ) (p:ℤ×ℤ):ℕ×ℕ×ℕ:=
  (((r:ℤ)+p.1).toNat,((s:ℤ)+p.2).toNat,((t:ℤ)-p.1-p.2).toNat)

theorem transportCentersToNat_map (r s t:ℕ) (p:ℕ×ℕ) (hp:p∈transportMultiTriangle (r+s+t)):
    transportCentersToNat r s t (transportCenterEmbedding r s p)=(p.1,p.2,r+s+t-p.1-p.2):=by
  have h:= (transportMultiTriangle_mem _ _).mp hp
  change (((r:ℤ)+((p.1:ℤ)-r)).toNat,((s:ℤ)+((p.2:ℤ)-s)).toNat,((t:ℤ)-((p.1:ℤ)-r)-((p.2:ℤ)-s)).toNat)=_
  have h₁:(r:ℤ)+((p.1:ℤ)-r)=(p.1:ℤ):=by ring
  have h₂:(s:ℤ)+((p.2:ℤ)-s)=(p.2:ℤ):=by ring
  have h₃:(t:ℤ)-((p.1:ℤ)-r)-((p.2:ℤ)-s)=((r+s+t-p.1-p.2:ℕ):ℤ):=by omega
  rw [h₁,h₂,h₃]
  simp

noncomputable def transportMultiCenteredMass (r s t:ℕ) (p:ℤ×ℤ):ℝ:=
  let h:=transportCentersToNat r s t p
  transportMultinomialMass r s t h.1 h.2.1 h.2.2

theorem transportMultiCenteredMass_map (r s t:ℕ) (p:ℕ×ℕ) (hp:p∈transportMultiTriangle (r+s+t)):
    transportMultiCenteredMass r s t (transportCenterEmbedding r s p)=
      transportMultinomialMass r s t p.1 p.2 (r+s+t-p.1-p.2):=by
  unfold transportMultiCenteredMass
  rw [transportCentersToNat_map r s t p hp]

theorem transportCenteredTriangle_sum (r s t:ℕ):
    ∑ p∈transportCenteredTriangle r s t,transportMultiCenteredMass r s t p=
      ∑ p∈transportMultiTriangle (r+s+t),transportMultinomialMass r s t p.1 p.2 (r+s+t-p.1-p.2):=by
  unfold transportCenteredTriangle
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  exact fun p hp=>transportMultiCenteredMass_map r s t p hp

theorem transportCenteredTriangle_tail (r s t:ℕ) (hr:0<r) (hs:0 < s) (ht:0 < t)
    (u v:ℝ) (hu:0≤u) (hv:0≤v) (huR:u≤(r:ℝ)/2) (hvS:v≤(s:ℝ)/2):
    ∑ p∈(transportCenteredTriangle r s t).filter (fun p=>u < |(p.1:ℝ)| ∨ v < |(p.2:ℝ)|),
      transportMultiCenteredMass r s t p≤2*Real.exp (-u^2/(3*(r:ℝ)))+2*Real.exp (-v^2/(3*(s:ℝ))):=by
  classical
  rw [Finset.sum_filter,transportCenteredTriangle,Finset.sum_map]
  have he (p:ℕ×ℕ) (hp:p∈transportMultiTriangle (r+s+t)):
      (if u < |(((transportCenterEmbedding r s p).1:ℤ):ℝ)| ∨ v < |(((transportCenterEmbedding r s p).2:ℤ):ℝ)|
        then transportMultiCenteredMass r s t (transportCenterEmbedding r s p) else 0)=
      (if u < |(p.1:ℝ)-r| ∨ v < |(p.2:ℝ)-s| then transportMultinomialMass r s t p.1 p.2 (r+s+t-p.1-p.2) else 0):=by
    rw [transportMultiCenteredMass_map r s t p hp]
    change (if u < |(((p.1:ℤ)-r:ℤ):ℝ)| ∨ v < |(((p.2:ℤ)-s:ℤ):ℝ)| then _ else 0)=_
    push_cast
    rfl
  rw [Finset.sum_congr rfl he,←Finset.sum_filter]
  exact transport_multi_bad_tail r s t hr hs ht u v hu hv huR hvS

theorem transportCenteredTriangle_valid (r s t:ℕ) (p:ℤ×ℤ)
    (h₁:-(r:ℤ)≤p.1) (h₂:-(s:ℤ)≤p.2) (h₃:p.1+p.2≤(t:ℤ)):
    p∈transportCenteredTriangle r s t:=by
  unfold transportCenteredTriangle
  rw [Finset.mem_map]
  let h:=((r:ℤ)+p.1).toNat
  let i:=((s:ℤ)+p.2).toNat
  have hh:(h:ℤ)=(r:ℤ)+p.1:=Int.toNat_of_nonneg (by omega)
  have hi:(i:ℤ)=(s:ℤ)+p.2:=Int.toNat_of_nonneg (by omega)
  refine ⟨(h,i),(transportMultiTriangle_mem _ _).2 (by dsimp only; omega),?_⟩
  change ((h:ℤ)-r,(i:ℤ)-s)=p
  apply Prod.ext
  · change (h:ℤ)-r=p.1; omega
  · change (i:ℤ)-s=p.2; omega
end YangEvenCuts
