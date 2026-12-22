module

public import Toth.Aligned

/-! A finite time mesh eventually preserves every prefix of every path through the cut region. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter

namespace Toth
namespace Trace

namespace Dial


open Slots Readers

def bins (ω : Sample) (n : ℕ) : Names :=
  fun i t => (t.1,(bin n (time (ω i) t)).val)

variable {s : ℝ} {F : Finset Edge} {n : ℕ} {U C : Set Site} {ω : Sample}

theorem screen_lit (s : ℝ) (F : Finset Edge) (n : ℕ) (ω : Sample)
    {i : ℕ} (hi : i < pieces s) {u : Tick} (hf : u.1 ∈ F) :
    (screen (input s F (bin n) ω)).lit i u ↔
      ∃ t, occurs (ω i) t ∧ bins ω n i t = u := by
  constructor
  · rintro ⟨⟨⟨j,hj⟩,⟨e,he⟩,k⟩,h,h'⟩
    change (j,e,k.val) = (i,u) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨l,hl,hk⟩ := (bits_true (cut := bin n) (ω j e) k).mp h'
    exact ⟨(e,l),hl,Prod.ext rfl (congrArg Fin.val hk)⟩
  rintro ⟨t,ht,rfl⟩
  exact ⟨(⟨i,Finset.mem_range.mpr hi⟩,⟨t.1,hf⟩,bin n (time (ω i) t)),rfl,
    (bits_true (cut := bin n) (ω i t.1) (bin n (time (ω i) t))).mpr ⟨t.2,ht,rfl⟩⟩

theorem mesh_align (s : ℝ) (F : Finset Edge) :
    ∀ᵐ ω ∂law s, ∀ᶠ n in atTop, Align (real ω)
      (screen (input s F (bin n) ω)) s F (bins ω n) := by
  filter_upwards [Reversal.no_ties s] with ω hω
  have hall := (eventually_all_finset (Finset.range (pieces s))).mpr
    (fun i _ => separate (ω i) F)
  filter_upwards [hall] with n hn
  refine ⟨fun _ _ => rfl,fun i hi t hf ht => (screen_lit s F n ω hi
    (u := bins ω n i t) hf).mpr ⟨_,ht,rfl⟩,
    fun _ hi _ hf => (screen_lit s F n ω hi hf).mp,?_⟩
  intro i hi t ht ha u hu hb
  change rank (bins ω n i t) ≤ rank (bins ω n i u) ↔ (tickOrder (ω i)).le t u
  rw [Frame.order_time (hω i)]
  have sep {x y : Tick} (hx : x ∈ ticks F (ω i)) (hy : y ∈ ticks F (ω i))
      (e : time (ω i) x < time (ω i) y) :
      rank (bins ω n i x) < rank (bins ω n i y) :=
    Prod.Lex.lt_iff.mpr (.inl (hn i (Finset.mem_range.mpr hi) x hx y hy e))
  have ht' : t ∈ ticks F (ω i) := mem_ticks.mpr ⟨ht,ha⟩
  have hu' : u ∈ ticks F (ω i) := mem_ticks.mpr ⟨hu,hb⟩
  rcases lt_trichotomy (time (ω i) t) (time (ω i) u) with h|h|h
  · exact iff_of_true (sep ht' hu' h).le h.le
  · simp only [hω i h,le_refl]
  exact iff_of_false (sep hu' ht' h).not_ge h.not_ge

def pins (s : ℝ) (F : Finset Edge) (ω : Sample) :=
  (Finset.range (pieces s)).biUnion fun i =>
    (ticks F (ω i)).image fun t => ((i,t) : Pin)

@[simp] theorem mem_pins {g : Pin} :
    g ∈ pins s F ω ↔ g.1 < pieces s ∧ g.2.1 ∈ F ∧ (real ω).lit g.1 g.2 := by
  rcases g with ⟨i,t⟩
  simp [pins,mem_ticks,real,occurs]

def accepted (s : ℝ) (F : Finset Edge) (U C : Set Site) (P : Edge → Logbook → Prop)
    (ω : Sample) :=
  (pins s F ω).filter fun g => accepts (real ω) s U C g P

def number (s : ℝ) (F : Finset Edge) (U C : Set Site) (P : Edge → Logbook → Prop)
    (ω : Sample) : ℝ :=
  (accepted s F U C P ω).card

theorem pin_card_le (s : ℝ) (F : Finset Edge) (ω : Sample) :
    ((pins s F ω).card : ℝ) ≤ total s F ω := by
  rw [total,Finset.sum_coe_sort _ (fun i => ∑ e ∈ F, ((ω i e).1 : ℝ))]
  apply (Nat.cast_le.mpr (Finset.card_biUnion_le (s := Finset.range (pieces s))
    (t := fun i => (ticks F (ω i)).image fun t => ((i,t) : Pin)))).trans
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  have h : (ticks F (ω i)).card ≤ ∑ e ∈ F, (ω i e).1 := by
    apply Finset.card_biUnion_le.trans
    exact Finset.sum_le_sum fun e _ => Finset.card_image_le.trans (by simp)
  exact (Nat.cast_le.mpr (Finset.card_image_le.trans h)).trans (by simp)

def prizes (U C : Set Site) (P : Edge → Logbook → Prop) (x : At s F n → Bool) :=
  (Finset.univ.filter fun i : At s F n => accepts (screen x) s U C (pin i) P).image pin

theorem prize_count (U C : Set Site) (P : Edge → Logbook → Prop) (x : At s F n → Bool) :
    Readers.count (claim U C P) x = ((prizes U C P x).card : ℝ) := by
  simp only [Readers.count,claim,Finset.sum_boole,prizes,Finset.card_image_of_injective _ pin_inj]

theorem mem_prizes {P : Edge → Logbook → Prop} {x : At s F n → Bool} {g : Pin} :
    g ∈ prizes U C P x ↔ accepts (screen x) s U C g P := by
  constructor
  · rintro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hi).2
  intro h
  obtain ⟨i,he,_⟩ := h.2.1
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm ▸ h⟩,he⟩

theorem prizes_eq {x : At s F n → Bool} {f : Names}
    (hc : covers F U) (e : Align (real ω) (screen x) s F f) (P : Edge → Logbook → Prop) :
    prizes U C P x = (accepted s F U C P ω).image (renamePin f) := by
  ext g
  rw [mem_prizes,Finset.mem_image]
  constructor
  · intro h
    obtain ⟨i,he,_⟩ := h.2.1
    have hi : g.1 < pieces s := by
      rw [← show pin i = g from he]
      exact Finset.mem_range.mp i.1.property
    have hf : g.2.1 ∈ F := by
      rw [← show pin i = g from he]
      exact i.2.1.property
    obtain ⟨t,ht,hg⟩ := e.onto g.1 hi g.2 hf h.2.1
    have heq : renamePin f (g.1,t) = g := Prod.ext rfl hg
    have htF : t.1 ∈ F := by rwa [← e.edge g.1 t,hg]
    exact ⟨(g.1,t),Finset.mem_filter.mpr ⟨mem_pins.mpr ⟨hi,htF,ht⟩,
      (e.accepts_eq (g := (g.1,t)) hc ht hi htF P).mp (by rwa [heq])⟩,heq⟩
  rintro ⟨u,hu,rfl⟩
  obtain ⟨h,k⟩ := Finset.mem_filter.mp hu
  obtain ⟨hi,hf,ht⟩ := mem_pins.mp h
  exact (e.accepts_eq hc ht hi hf P).mpr k


theorem count_aligned {x : At s F n → Bool} {f : Names}
    (hc : covers F U) (e : Align (real ω) (screen x) s F f) (C : Set Site)
    (P : Edge → Logbook → Prop) :
    Readers.count (claim U C P) x = number s F U C P ω := by
  rw [prize_count,prizes_eq hc e,number,Finset.card_image_of_injOn]
  rintro ⟨i,t⟩ h ⟨j,u⟩ k eq
  obtain ⟨rfl,he⟩ := Prod.mk.inj eq
  obtain ⟨hi,ht,ha⟩ := mem_pins.mp (Finset.mem_filter.mp h).1
  obtain ⟨_,hu,hb⟩ := mem_pins.mp (Finset.mem_filter.mp k).1
  exact Prod.ext rfl (e.inj hi ht ha hu hb he)

theorem number_aligned (s : ℝ) (hc : covers F U) (C : Set Site) (P : Edge → Logbook → Prop) :
    ∀ᵐ ω ∂law s, ∀ᶠ n in atTop,
      Readers.count (claim U C P) (input s F (bin n) ω) = number s F U C P ω := by
  filter_upwards [mesh_align s F] with ω h
  filter_upwards [h] with n hn
  exact count_aligned hc hn C P


theorem prize_bound (s : ℝ) (F : Finset Edge) (n : ℕ) (ω : Sample)
    (U C : Set Site) (P : Edge → Logbook → Prop) :
    |Readers.count (claim U C P) (input s F (bin n) ω)| ≤ total s F ω := by
  rw [prize_count,abs_of_nonneg (Nat.cast_nonneg _)]
  apply le_trans _ (pin_card_le s F ω)
  apply Nat.cast_le.mpr
  refine le_trans (Finset.card_le_card (t := (pins s F ω).image (renamePin (bins ω n))) ?_)
    Finset.card_image_le
  intro g hg
  have h := (mem_prizes.mp hg).2.1
  obtain ⟨i,hi,_⟩ := (mem_prizes.mp hg).2.1
  have hi' : g.1 < pieces s := by
    rw [← show pin i = g from hi]
    exact Finset.mem_range.mp i.1.property
  have hf : g.2.1 ∈ F := by
    rw [← show pin i = g from hi]
    exact i.2.1.property
  obtain ⟨t,ht,he⟩ := (screen_lit s F n ω hi' hf).mp h
  have hc : t.1 ∈ F := by rw [← he] at hf; exact hf
  exact Finset.mem_image.mpr ⟨(g.1,t),mem_pins.mpr ⟨hi',hc,ht⟩,Prod.ext rfl he⟩


end Dial
end Trace
end Toth
