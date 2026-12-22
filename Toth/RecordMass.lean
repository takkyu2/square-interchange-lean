module

public import Toth.Periphery
public import Toth.OpenPrice

/-! Spatial restrictions for the measure of a single record. -/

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

namespace Renewal

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

namespace Billing

open Shell Budgeting

variable {I : Type*} {c : Site → I} {x y u a b' : Point} {R T : Log}
  {m n : ℕ} {Y G Z : Group} {J : Finset Edge} {f : Labelling} {V : Finset Point → Point → Bool}
  {K : ℝ≥0∞} {U E F : Set Sample}


def rooms (D : Finset Site) (c : Site → I) := D.image fun x => area D c (c x)

theorem placed (x : Point) (a : x.1 ∈ D) : zone D c x ∈ rooms D c :=
  Finset.mem_image.mpr ⟨x.1,a,rfl⟩

theorem located (h : x ∈ keys (data s D C c ω)) (k : unit c x = unit c y) :
    x ∈ gates s ω (zone D c y) C := by
  rw [mem_gates]
  have := source_mem.mp h
  unfold feed zone at *
  rwa [k] at this

theorem changes (g : A = zone D c x) (a : x ∈ gates s ω A C)
    (b : y ∈ gates s ω A C) (h : Insertion s A C x y d ω ξ) :
    data s D C c ξ = turn x y (data s D C c ω) := by
  have e : replace (core A) ω ξ = ξ := by
    funext i t
    by_cases l : t ∈ core A
    · simp [replace,l]
    simp [replace,l,h.outside i t l]
  have l : replace (core A) ω ω = ω := by funext i t;simp [replace]
  rw [← e]
  have r : reports s A ω C (dest s (replace (core A) ω ω) A C ∘ Equiv.swap x y) ξ := by
    intro p j
    rw [e,l,comp_apply,h.changed p (mem_gates.mp j)]
  simpa only [l] using reports_data g a b r

theorem retained {y₀ : ℝ} (t : Preserves s (rooms D c) Z H C y₀ ω ξ) :
    data s D C c ω = data s D C c ξ := by
  ext ⟨p,q⟩
  by_cases m : p.1 ∈ D
  · rw [← book_at,← book_at,t.books _ (placed _ m)]
  exact iff_of_false (fun e => m (data_mem.mp e).1.mem) (fun e => m (data_mem.mp e).1.mem)

def Locked (J : Finset Edge) (F : Set Sample) :=
  ∀ ω ∈ F, ∀ ξ, (∀ i e, e ∉ J → ω i e = ξ i e) → ξ ∈ F

theorem locked_all (J : Finset Edge) : Locked J univ := fun _ _ _ _ => trivial

theorem Locked.known {t : ℝ} (j : Locked J F) (a : ω ∈ F) (h : Preserves s W Z H C t ω ξ)
    (w : footprint Z ⊆ J) : ξ ∈ F :=
  j ω a ξ fun _ e o => h.localize _ e (mt (@w _) o)

theorem Locked.insert (j : Locked J F) (a : ω ∈ F) (h : Insertion s A C x y d ω ξ)
    (w : core A ⊆ J) : ξ ∈ F :=
  j ω a ξ fun _ e o => h.outside _ e (mt (@w _) o)

def restricted (v : Score) (F : Set Sample) := F.indicator v

theorem restricted_le (v : Score) (F : Set Sample) (ω : Sample) :
    restricted v F ω ≤ v ω := indicator_le_self' (fun _ _ => bot_le) _

def total (s : ℝ) (v : Score) (F : Set Sample) :=
  ∫⁻ ω, restricted v F ω ∂law s

structure Weight (s : ℝ) (v : Score) : Prop where
  meas : Measurable v
  finite : (∫⁻ ω, v ω ∂law s) ≠ ∞

theorem Weight.part (h : Weight s v) (e : MeasurableSet F) : Weight s (restricted v F) :=
  ⟨h.meas.indicator e,ne_top_of_le_ne_top h.finite (lintegral_mono (restricted_le v F))⟩

def withLog (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) (R : Log) :=
  {ω | data s D C c ω = R}

theorem log_meas (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) (R : Log) :
    MeasurableSet (withLog s D C c R) :=
  (data_meas s D C c) (measurableSet_singleton R)

theorem FixedCost_restrict (r : FixedCost s (rooms D c) Z C m v ω)
    (j : Locked J F) (foot : footprint Z ⊆ J) :
    FixedCost s (rooms D c) Z C m (restricted v (F ∩ withLog s D C c R)) ω := by
  intro H u ξ t
  by_cases g : ω ∈ F ∩ withLog s D C c R
  · have h : ξ ∈ F ∩ withLog s D C c R :=
      ⟨j.known g.1 t foot,(retained t).symm.trans g.2⟩
    simp only [restricted,indicator_of_mem g,indicator_of_mem h]
    exact r H u ξ t
  rw [restricted,indicator_of_notMem g]
  exact bot_le


structure SwapRate (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (J : Finset Edge) (V : Finset Point → Point → Bool) (v : Score) (K : ℝ≥0∞) : Prop where
  weight : Weight s v
  cost : ∀ R x y, x ∈ keys R → y ∈ keys R → unit c x = unit c y → V (keys R) x = true →
    ∀ F, MeasurableSet F → Locked J F →
      total s v (F ∩ withLog s D C c R) ≤ K * total s v (F ∩ withLog s D C c (turn x y R))

def Allowed (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) (f : Labelling)
    (m d : ℕ) (J : Finset Edge) (v : Score) (R : Log) (x : Point) :=
  let A := zone D c x
  let W := rooms D c
  let Z := campus W f A m
  footprint Z ⊆ J ∧ ∃ Y G : Group, ∀ᵐ ω ∂law s, v ω ≠ 0 → data s D C c ω = R →
    Situated s C Z Y G m ω ∧ FixedCost s W Z C m v ω ∧
    (gates s ω A C).card + 1 < A.card ∧
    ∀ y η, Insertion s A C x y d ω η → v ω ≤ v η

theorem allowed_rate (j : Plot s m d (rooms D c) f) (z : Base s m d)
    (w : Weight s v) (h : ∀ R x, x ∈ keys R → V (keys R) x = true →
      Realized s D C c R → Allowed s D C c f m d J v R x) :
    SwapRate s D C c J V v (ENNReal.ofReal (bill m d)) := by
  refine ⟨w,?_⟩
  intro R x y a b k t F u o
  by_cases e : Realized s D C c R
  · obtain ⟨l,Y,G,r⟩ := h _ _ a t e
    have g := w.part (u.inter (log_meas s D C c R))
    refine j.exchange (C := C) z (placed x (e.use a)) rfl (Y := Y) (G := G) ?_ g.meas
      (w.meas.indicator (u.inter (log_meas ..))) g.finite ?_
    · filter_upwards [r] with ω p i
      unfold restricted at i
      have q := Set.mem_of_indicator_ne_zero i
      rw [indicator_of_mem q] at i
      exact ⟨(p i q.2).1,FixedCost_restrict (p i q.2).2.1 o l⟩
    filter_upwards [r] with ω p i
    unfold restricted at i ⊢
    have q := Set.mem_of_indicator_ne_zero i
    rw [indicator_of_mem q] at i ⊢
    have g : data s D C c ω = R := q.2
    obtain ⟨_,_,b₁,b₂⟩ := p i g
    have r₁ := located (g.symm ▸ a : x ∈ keys (data s D C c ω)) rfl
    have r₂ := located (g.symm ▸ b : y ∈ keys (data s D C c ω)) k.symm
    refine ⟨x,y,r₁,r₂,b₁,?_⟩
    intro η p
    have a' : zone D c x ∈ campus (rooms D c) f (zone D c x) m :=
      neighbour.mpr ⟨placed x (e.use a),by simp [spacing]⟩
    have l' := core_le (Finset.singleton_subset_iff.mpr a')
    rw [Finset.singleton_biUnion] at l'
    have y' : η ∈ F ∩ withLog s D C c (turn x y R) :=
      ⟨o.insert q.1 p (l'.trans l),(changes rfl r₁ r₂ p).trans (congrArg (turn x y) g)⟩
    rw [indicator_of_mem y']
    exact b₂ _ _ p
  have v' : F ∩ withLog s D C c R = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω q => e ⟨ω,q.2⟩
  rw [v',total,restricted,Set.indicator_empty]
  simp

end Billing
end Renewal
end Account
end Room
end Trace
end Toth
