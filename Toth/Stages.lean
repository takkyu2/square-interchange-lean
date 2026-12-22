module

public import Toth.Enclosure
public import Toth.Service

/-! Combine restricted comparisons in sequence. The sets of acceptable samples may weaken at every step. -/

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

open Filter
variable {J : Finset Edge} {U V : Set Sample} {M : Finset Site}
  {b : ℝ} {keep : Point → Bool} {G : ℕ → Set Sample} {i n : ℕ}

def Boundaries (s : ℝ) (A : Finset Site) (C : Set Site) (J : Finset Edge)
    (U V : Set Sample) (K : ℝ≥0∞) :=
  ∃ (F : Finset (Finset Site)) (W : Finset Site → Set Sample)
      (b : ℝ) (d : ℕ), U ⊆ ⋃ M ∈ F, W M ∧
    (∀ M ∈ F, Enclosure s A M C J (W M) V b d) ∧
    (∑ M ∈ F, Cue.price s M b d) ≤ K

def Prepared (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (J : Finset Edge) (keep : Point → Bool) (G : ℕ → Set Sample) (K : ℝ≥0∞) :=
  (∀ i, MeasurableSet (G i)) ∧ ∀ i < 3, ∀ p : Point, p.1 ∈ D → keep p = true →
    Boundaries s (zone D c p) C J (G i) (G (i+1)) K

def Available (s : ℝ) (J : Finset Edge) (ω : Sample) :=
  ∀ M : Finset Site, ∀ᵐ ζ ∂law s, Fair s (replace J ω ζ) M

theorem Boundaries.pay (u : Boundaries s (zone D c x) C J U V K)
    (v : MeasurableSet V) (fair : Available s J ω)
    (hx : x ∈ keys R) (hy : y ∈ keys R) (e : unit c x = unit c y) :
    portionOf s D C c J ω U R ≤ K * portionOf s D C c J ω V (turn x y R) := by
  obtain ⟨F,W,b,d,h,t,r⟩ := u
  let Z (M : Finset Site) := {ζ | replace J ω ζ ∈ W M ∧ data s D C c (replace J ω ζ) = R}
  have y : portionOf s D C c J ω U R ≤ law s (⋃ M ∈ F, Z M) := by
    apply measure_mono
    rintro ζ ⟨u,k⟩
    obtain ⟨M,l,m⟩ := mem_iUnion₂.mp (h u)
    exact mem_iUnion₂.mpr ⟨_,l,m,k⟩
  refine y.trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right r bot_le)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun M l => (t _ l).pay v (fair M) hx hy e

theorem realized_part (u : portionOf s D C c J ω U R ≠ 0) : Realized s D C c R := by
  obtain ⟨ζ,_,k⟩ := section_exists u
  exact ⟨ζ,k⟩

variable {a b' r : Point} {g : Point → Point ⊕ Point}

theorem Prepared.step (v : Prepared s D C c J keep G K) (f : Available s J ω) (bi : i < 3)
    (ha : a ∈ keys R) (hb : b' ∈ keys R)
    (u : portionOf s D C c J ω (G i) R ≠ 0)
    (t : Step (unit c) keep (.inl a) (.inl b') (mapOf D C R) g) :
    ∃ T, portionOf s D C c J ω (G (i+1)) T ≠ 0 ∧ keys T = keys R ∧ mapOf D C T = g ∧
      portionOf s D C c J ω (G i) R ≤ K * portionOf s D C c J ω (G (i+1)) T := by
  obtain ⟨x,y,m,n,l⟩ := t
  have h := realized_part u
  obtain ⟨P,Q,p,q,j,k,r,_,_,_,m₁,m₂,z⟩ := m
  have hx := h.path p j ha (p := x) (by simp [m₁])
  have hy := h.path q k hb (p := y) (by simp [m₂])
  have w := (v.2 i bi _ (h.use hx) z.1).pay (v.1 _) f hx hy l.same
  refine ⟨turn x y R,fun m => u (nonpos_iff_eq_zero.mp (by simpa [m] using w)),keys_turn hx hy,?_,w⟩
  have e := h.swaps hx hy l.distinct l.same
  funext t
  by_cases tx : t = x
  · subst t;exact e.left.trans l.left.symm
  by_cases ty : t = y
  · subst t;exact e.right.trans l.right.symm
  exact (e.other _ tx ty).trans (l.other _ tx ty).symm


theorem Prepared.three (v : Prepared s D C c J keep G K) (k0 : Available s J ω)
    (ha : a ∈ keys R) (hb : b' ∈ keys R) (hr : r ∈ keys R)
    (u : portionOf s D C c J ω (G 0) R ≠ 0)
    (t : Three (unit c) keep (.inl a) (.inl b') (.inl r) (mapOf D C R) g) :
    ∃ T, portionOf s D C c J ω (G 3) T ≠ 0 ∧ keys T = keys R ∧ mapOf D C T = g ∧
      portionOf s D C c J ω (G 0) R ≤ K^3 * portionOf s D C c J ω (G 3) T := by
  obtain ⟨f,l,p,q,z⟩ := t
  obtain ⟨L,uL,kL,rfl,t₁⟩ := v.step k0 (by decide) ha hr u p
  obtain ⟨M,uM,kM,rfl,t₂⟩ := v.step k0 (by decide) (kL.symm ▸ hb) (kL.symm ▸ ha) uL q
  have k := kM.trans kL
  obtain ⟨T,uT,kT,hT,t₃⟩ := v.step k0 (by decide) (k.symm ▸ hb) (k.symm ▸ hr) uM z
  refine ⟨T,uT,kT.trans k,hT,?_⟩
  refine t₁.trans ((mul_le_mul_of_nonneg_left
    (t₂.trans (mul_le_mul_of_nonneg_left t₃ bot_le)) bot_le).trans ?_)
  rw [pow_succ,pow_two,← mul_assoc,← mul_assoc]




theorem Prepared.realize {X Y : Site} {a : Ticket}
    (v : Prepared s D C c J keep G K) (f : Available s J ω) (k : 1 ≤ K)
    (u : portionOf s D C c J ω (G 0) R ≠ 0)
    (t : Move D c keep X Y a R (mapOf D C R) g) :
    ∃ T, Connect s D C c keep X Y R a T ∧ mapOf D C T = g ∧
      portionOf s D C c J ω (G 0) R ≤ K^3 * phase s D C c J ω T := by
  have h := realized_part u
  cases a with
  | none =>
    obtain ⟨T,m,l,rfl,z⟩ := v.step f (by decide) t.1 t.2.1 u t.2.2
    exact ⟨T,⟨h,realized_part m,l,t⟩,rfl,z.trans (mul_le_mul
      (le_self_pow₀ k (by decide)) (section_le ..) bot_le bot_le)⟩
  | some p =>
    obtain ⟨T,m,l,rfl,z⟩ := v.three f t.1 t.2.1 t.2.2.1 u t.2.2.2.2.2.2
    exact ⟨T,⟨h,realized_part m,l,t⟩,rfl,z.trans (mul_le_mul_of_nonneg_left
      (section_le ..) bot_le)⟩

end Account
end Room
end Trace
end Toth
