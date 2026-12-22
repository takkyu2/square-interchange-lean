module

public import Toth.Restricted

/-! Restricted comparison across the whole interior, with an exact lower bound on the transported mass. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Account

open Slots Slots.Cuts MeasureTheory Wiring Records Records.Given
open scoped ENNReal

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}

open Selection Quota Marks Marks.Bands Marks.Bands.Cover

variable {X Y : Site} {keep : Point → Bool} {J : Finset Edge}
  {back : Log → Finset Point} {n N : ℕ} {B δ : ℝ}


def across (s : ℝ) (D : Finset Site) (c : Site → ℕ) (keep : Point → Bool)
    (X Y : Site) (back : Log → Finset Point) (n N : ℕ) (K : ℝ≥0∞) :=
  (service s D c keep X Y back n N).bids s (data s D {X,Y} c) (core D) (K^3)

theorem across_effect {c : Site → ℕ} (hx : X ∈ D) (hy : Y ∈ D) (ne : X ≠ Y)
    (reg : ∀ i, Regular (ω i)) (reg' : ∀ i, Regular (ξ i)) (sk : Skin s D {X,Y} ω ξ)
    (t : across s D c keep X Y back n N K ω (data s D {X,Y} c ω) (data s D {X,Y} c ξ) ≠ 0) :
    Effective s D X Y ω ξ := by
  have cx : X ∈ ({X,Y} : Set Site) := by simp
  have cy : Y ∈ ({X,Y} : Set Site) := by simp
  rcases Menu.pause_acts t with ⟨a,v⟩|⟨h,k⟩
  · have ch := (Connect.route (a := proposed a) v).effect sk hx hy cx cy ne
    refine ⟨fun _ d => ch.on_marks sk hx hy cx cy reg reg' d,fun _ _ _ e l =>
      ordinary e hx hy ⟨same ch sk hx hy cx cy reg reg' ?_⟩ l⟩
    rintro z (w|rfl|rfl) hz
    · exact (w hz).elim
    · exact cx
    exact cy
  exact ⟨fun _ d => Waiting.marks h sk k reg reg' hx hy ne d,
    fun _ _ _ e _ => (Waiting.dormant h reg hx hy).vacuous e hx hy ne⟩


structure Guarantee (s : ℝ) (D : Finset Site) (c : Site → ℕ) (keep : Point → Bool)
    (X Y : Site) (back : Log → Finset Point) (n N : ℕ) (K : ℝ≥0∞) (B δ : ℝ) : Prop where
  quota : 0 < n
  pos : 1 ≤ K
  pt : X ∈ D ∧ Y ∈ D
  distinct : X ≠ Y
  fee : ((n+N+n : ℕ):ℝ≥0∞) * (K^3 / (n:ℝ≥0∞)) ≤ ENNReal.ofReal B
  guarantee : ∃ G U, Prepared s D {X,Y} c (core D) keep G K ∧ U ⊆ G 0 ∧
    MeasurableSet U ∧ 1 ≤ law s U + ENNReal.ofReal δ ∧
    ∀ ζ ∈ U, Both s ζ D X Y → Supply s D c keep X Y back n N (data s D {X,Y} c ζ)

section

variable {c : Site → ℕ} (h : Guarantee s D c keep X Y back n N K B δ)

include h

theorem Guarantee.table :
    Balance s (Quota.pure (data s D {X,Y} c)) (incident D) (core D)
      (across s D c keep X Y back n N K) B :=
  Menu.balance _ _ h.quota (Finset.filter_subset ..) (location s D {X,Y} c) (data_meas ..) h.fee

theorem Guarantee.total :
    1 ≤ (∫⁻ ω, ∑' i, ∑' j, across s D c keep X Y back n N K ω i j ∂law s) + ENNReal.ofReal δ := by
  obtain ⟨G,U,v,a,m,u,r⟩ := h.guarantee
  refine u.trans (add_le_add ?_ le_rfl)
  rw [section_sum (data_meas s D {X,Y} c) m s (core D)]
  apply lintegral_mono_ae
  filter_upwards [distributes s (core D)] with ω f
  exact tsum_le_tsum fun R => service_protects h.quota h.pos v f a h.pt r

theorem Guarantee.effects (hs : 0 < s) :
    let r := Quota.pure (data s D {X,Y} c)
    ∀ᵐ z ∂pairLaw s, ∀ i j, r z.1 i ≠ 0 → r (replace (core D) z.1 z.2) j ≠ 0 →
      across s D c keep X Y back n N K z.1 i j ≠ 0 →
      Effective s D X Y z.1 (replace (core D) z.1 z.2) := by
  intro r
  have mf : MeasurePreserving Prod.fst (pairLaw s) (law s) := measurePreserving_fst
  have a := mf.quasiMeasurePreserving.ae (ae_regular s hs)
  have b := (Refresh.swap_mp s (core D)).quasiMeasurePreserving.ae a
  filter_upwards [a,b] with z hω hξ
  intro i j t u f
  obtain rfl := pure_iff.mp t
  obtain rfl := pure_iff.mp u
  exact across_effect h.pt.1 h.pt.2 h.distinct hω hξ ((show Selection.inner (core D) D from fun _ m => core_iff.mp m).skin ..) f

theorem Guarantee.offer (hs : 0 < s) (lb : 1 ≤ B) {L : ℝ} {R : ℕ}
    (rad : ∀ e ∈ incident D, e.1 ∈ square R) (size : (D.card:ℝ) ≤ L^2)
    (cost : (2*(2*R:ℕ)+1 : ℝ)*B ≤ L) : Offer s X Y δ L := by
  refine ⟨_,_,_,_,_,_,_,h.table.plan lb h.pt ?_,by rw [h.table.total];exact h.total,rad,size,cost⟩
  filter_upwards [h.effects hs] with z hz
  intro u
  obtain ⟨i,j,a,b,v⟩ := Selection.active u
  exact (hz i j a b v).1

end

theorem Guarantee.contract {m i H : ℕ} {g : ℝ} {c : Site → ℕ}
    (h : Guarantee s D c keep X Y back n N K B (tolerance g))
    (hs : 0 < s) (hb : 0 ≤ B) (hg : 0 ≤ g)
    (small : covered m i D) (size : D.card ≤ H*2^(2*(m+i))) :
    ∃ Q : Type, Countable Q ∧ ∃ r A J W f u,
      Contract s m i H X Y (B * penalty i) g Q r A J W f u := by
  refine ⟨Log,inferInstance,_,_,_,_,_,_,ordinary_fund h.table hb hg h.total _,size,?_⟩
  filter_upwards [h.effects hs] with z hz
  intro a b e f k
  exact ⟨_,penalty_pos i,le_rfl,(hz a b e f k).2 m i H small size⟩

end Account
end Room
end Trace
end Toth
