module

public import Toth.Accounting

/-! Conditional probabilities of the entire grid of subdomains under a common independent redraw. -/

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

variable {J : Finset Edge}

theorem within_redraw {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U]
    {m : Sample → U} (h : Measurable m) {H : Finset Edge} (j : H ⊆ J) (ω : Sample)
    (s : ℝ) (u : U) :
    chance s m J ω u = ∫⁻ ζ, chance s m H (replace J ω ζ) u ∂law s := by
  have e : MeasurableSet (read m J ω ⁻¹' {u}) :=
    (measurableSet_singleton _).preimage (given_meas h _ _)
  have p := measure_replace s H
  unfold Given.chance Records.weight
  rw [← p.measure_preimage e.nullMeasurableSet,pairLaw,Measure.prod_apply (e.preimage p.measurable)]
  apply lintegral_congr
  intro ζ
  apply congrArg (law s)
  ext ξ
  have eq : replace J ω (replace H ζ ξ) = replace H (replace J ω ζ) ξ := by
    funext i g
    by_cases l : g ∈ H
    · simp [replace,l,j l]
    simp [replace,l]
  change m (replace J ω (replace H ζ ξ)) = u ↔ m (replace H (replace J ω ζ) ξ) = u
  rw [eq]

def phase (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) (J : Finset Edge)
    (ω : Sample) := chance s (data s D C c) J ω

def Covers (s : ℝ) (C : Set Site) (J : Finset Edge)
    (ω : Sample) (K : ℝ≥0∞) (A : Finset Site) :=
  core A ⊆ J ∧ ∀ᵐ ζ ∂law s, Fair s (replace J ω ζ) A ∧ ∃ d, Priced s A (replace J ω ζ) C d K

theorem distributed (s : ℝ) (A : Finset Site) (J : Finset Edge) :
    ∀ᵐ ω ∂law s, ∀ᵐ ζ ∂law s, Fair s (replace J ω ζ) A :=
  Measure.ae_ae_of_ae_prod ((measure_replace s J).quasiMeasurePreserving.ae (fair s A))

theorem distributes (s : ℝ) (J : Finset Edge) :
    ∀ᵐ ω ∂law s, ∀ A : Finset Site, ∀ᵐ ζ ∂law s, Fair s (replace J ω ζ) A :=
  ae_all_iff.mpr fun A => distributed s A J

theorem Covers.bound (h : Covers s C J ω K (zone D c x))
    (hx : x ∈ keys R) (hy : y ∈ keys R) (t : unit c x = unit c y) :
    phase s D C c J ω R ≤ K^2 * phase s D C c J ω (turn x y R) := by
  have m := data_meas s D C c
  unfold phase
  rw [within_redraw m h.1,within_redraw m h.1 ω s (turn x y R),
    ← lintegral_const_mul _ (show Measurable (fun ζ => chance s (data s D C c)
        (core (zone D c x)) (replace J ω ζ) (turn x y R)) from
        (chance_meas s m _ _).comp (given_meas measurable_id J ω))]
  apply lintegral_mono_ae
  filter_upwards [h.2] with ζ hz
  obtain ⟨a,_,b⟩ := hz
  exact one_room rfl b a hx hy t

theorem realized_of_pos (h : phase s D C c J ω R ≠ 0) : Realized s D C c R := by
  by_contra k
  apply h
  have a : read (data s D C c) J ω ⁻¹' {R} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ζ l => k ⟨replace J ω ζ,l⟩
  exact (congrArg (law s) a).trans measure_empty

theorem Covers.positive (h : Covers s C J ω K (zone D c x))
    (hx : x ∈ keys R) (hy : y ∈ keys R) (t : unit c x = unit c y)
    (g : phase s D C c J ω R ≠ 0) : phase s D C c J ω (turn x y R) ≠ 0 := by
  intro b
  have u := h.bound hx hy t
  rw [b,mul_zero] at u
  exact g (nonpos_iff_eq_zero.mp u)

def common (D : Finset Site) (c : Site → I) :=
  (D.image c).biUnion fun v => core (area D c v)

theorem common_sub (D : Finset Site) (c : Site → I) :
    common D c ⊆ incident D := by
  intro e a
  obtain ⟨u,_,h⟩ := Finset.mem_biUnion.mp a
  exact incident_mono (Finset.filter_subset ..) (Finset.mem_filter.mp h).1

theorem core_common (D : Finset Site) (c : Site → I) (p : Point) :
    core (zone D c p) ⊆ common D c := by
  intro e h
  have m := (core_iff.mp h).1
  obtain ⟨a,b⟩ := Finset.mem_filter.mp m
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr ⟨_,a,b⟩,h⟩

theorem inner_common (D : Finset Site) (c : Site → I) :
    Selection.inner (common D c) D := by
  intro e a
  obtain ⟨u,_,h⟩ := Finset.mem_biUnion.mp a
  exact (core_iff.mp h).imp (fun v => (Finset.mem_filter.mp v).1)
    (fun v => (Finset.mem_filter.mp v).1)


theorem Realized.go (h : Realized s D C c R) (k : x ∈ keys R)
    (t : mapOf D C R x = .inl y) : y ∈ keys R := by
  obtain ⟨ω,rfl⟩ := h
  rw [read_map,Room.routes,toNext] at t
  have f := source_mem.mp k
  have a := (port.end_iff f).mp rfl
  rw [source_mem]
  split at t
  · rename_i g
    obtain rfl := Sum.inl.inj t
    exact Leaves.entry a f.mem g
  contradiction

theorem Realized.path (h : Realized s D C c R) {a : Route}
    (f : Follows (mapOf D C R) a) (m : inlet a = .inl x) (hx : x ∈ keys R)
    (k : p ∈ a.letters) : p ∈ keys R := by
  rcases a with ⟨l,t⟩
  change p ∈ l at k
  change source l (.inr t) = .inl x at m
  change Links _ l (.inr t) at f
  induction l generalizing x with
  | nil => contradiction
  | cons u l ih =>
    obtain rfl := Sum.inl.inj m
    rcases List.mem_cons.mp k with rfl|k
    · exact hx
    obtain ⟨e,q⟩ := f
    cases l with
    | nil => contradiction
    | cons v l => exact ih (h.go hx e) k rfl q

variable {keep : Point → Bool} {a b r : Point} {g : Point → Point ⊕ Point}

/-- The cost condition is used only for the units not hidden by the mask. -/
def Covered (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (J : Finset Edge) (ω : Sample) (keep : Point → Bool) (K : ℝ≥0∞) :=
  ∀ p, p.1 ∈ D → keep p = true → Covers s C J ω K (zone D c p)

theorem Covered.step (v : Covered s D C c J ω keep K) (ha : a ∈ keys R) (hb : b ∈ keys R)
    (u : phase s D C c J ω R ≠ 0)
    (t : Step (unit c) keep (.inl a) (.inl b) (mapOf D C R) g) :
    ∃ T, phase s D C c J ω T ≠ 0 ∧ keys T = keys R ∧ mapOf D C T = g ∧
      phase s D C c J ω R ≤ K^2 * phase s D C c J ω T := by
  obtain ⟨x,y,m,n,l⟩ := t
  have h := realized_of_pos u
  obtain ⟨P,Q,p,q,j,k,r,_,_,_,m₁,m₂,z⟩ := m
  have hx := h.path p j ha (p := x) (by simp [m₁])
  have hy := h.path q k hb (p := y) (by simp [m₂])
  have w := v _ (h.use hx) z.1
  refine ⟨turn x y R,w.positive hx hy l.same u,keys_turn hx hy,?_,w.bound hx hy l.same⟩
  have e := h.swaps hx hy l.distinct l.same
  funext t
  by_cases tx : t = x
  · subst t;exact e.left.trans l.left.symm
  by_cases ty : t = y
  · subst t;exact e.right.trans l.right.symm
  exact (e.other _ tx ty).trans (l.other _ tx ty).symm

theorem Covered.three (v : Covered s D C c J ω keep K)
    (ha : a ∈ keys R) (hb : b ∈ keys R) (hr : r ∈ keys R)
    (u : phase s D C c J ω R ≠ 0)
    (t : Three (unit c) keep (.inl a) (.inl b) (.inl r) (mapOf D C R) g) :
    ∃ T, phase s D C c J ω T ≠ 0 ∧ keys T = keys R ∧ mapOf D C T = g ∧
      phase s D C c J ω R ≤ K^6 * phase s D C c J ω T := by
  obtain ⟨f,l,p,q,z⟩ := t
  obtain ⟨L,uL,kL,rfl,t₁⟩ := v.step ha hr u p
  obtain ⟨M,uM,kM,rfl,t₂⟩ := v.step (kL.symm ▸ hb) (kL.symm ▸ ha) uL q
  have k := kM.trans kL
  obtain ⟨T,uT,kT,hT,t₃⟩ := v.step (k.symm ▸ hb) (k.symm ▸ hr) uM z
  refine ⟨T,uT,kT.trans k,hT,?_⟩
  refine t₁.trans ((mul_le_mul_of_nonneg_left
    (t₂.trans (mul_le_mul_of_nonneg_left t₃ bot_le)) bot_le).trans ?_)
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]


end Account
end Room
end Trace
end Toth
