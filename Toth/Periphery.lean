module

public import Toth.Estate

/-! Preserve the complete exterior alongside a finite neighbourhood of the selected room. -/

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

namespace Budgeting

open Shell
variable {m n i j t ℓ : ℕ} {x y : ℝ}

variable {ρ : Distances} {Y Z G : Group} {r : ℕ}


variable {W₀ : Group} {f : Labelling}

def centre (W : Group) (f : Labelling) (A : Finset Site) (m : ℕ) :=
  neighbourhood W (spacing f) A (52*m^1600)

theorem Labels.margin (h : Labels W f) (z : Base s m d) :
    Padded W (centre W f A m) (campus W f A m) := by
  have q : 1 ≤ m^1600 := one_le_pow₀ z.nat.le
  refine ⟨nested _ _ _ (by omega),neighbour_le,?_⟩
  intro B b e
  refine Finset.disjoint_left.mpr fun x k y => ?_
  obtain ⟨D,g,w⟩ := Finset.mem_biUnion.mp y
  obtain ⟨g,p⟩ := neighbour.mp g
  have i := h.touches D g B b fun v => Finset.disjoint_left.mp v w k
  have l := separation_triangle (f A) (f D) (f B)
  unfold spacing at *
  exact e (neighbour.mpr ⟨b,by unfold spacing;omega⟩)

theorem fixed_incident (r : Restricted W₀ H ω ξ) (o : Padded W W₀ Z) (u : Separate W)
    (h : H ⊆ Z) (a : A ∈ W) (b : A ∉ Z) :
    ∀ i e, e ∈ incident A → ω i e = ξ i e := by
  intro i e p
  refine r i e (Finset.disjoint_left.mp (o.2.2 _ a b) p) ?_
  intro k
  obtain ⟨B,q,l⟩ := Finset.mem_biUnion.mp k
  exact Finset.disjoint_left.mp (misses (u a (o.2.1 (h q)) (fun y => b (y ▸ h q)))) p l

structure Preserves (s : ℝ) (W Z H : Group) (C : Set Site) (y : ℝ)
    (ω ξ : Sample) : Prop where
  localize : ∀ i e, e ∉ footprint Z → ω i e = ξ i e
  count : ∀ i < pieces s, ∀ e ∉ H.biUnion core, (ω i e).1 = (ξ i e).1
  books : ∀ A ∈ W, book s ξ A C = book s ω A C
  flags : ∀ A ∈ W, Separated s A ω y ↔ Separated s A ξ y

theorem preserves (o : Padded W W₀ Z) (u : Separate W) (h : H ⊆ Z)
    (a : Flags s Z y ω) (j : Retains s Z H y ω ξ) (r : Restricted W₀ H ω ξ)
    (b : ∀ A ∈ Z, book s ξ A C = book s ω A C) :
    Preserves s W Z H C y ω ξ := by
  refine ⟨j.equal,j.count,?_,?_⟩
  · intro A x
    by_cases e : A ∈ Z
    · exact b A e
    exact (local_book s A C _ _ (fixed_incident r o u h x e)).symm
  intro A x
  by_cases e : A ∈ Z
  · exact iff_of_true (a _ e) (j.flag _ e)
  have g (i) (w) (l : w ∈ walls A) := fixed_incident r o u h x e i w (Finset.mem_filter.mp l).1
  exact ⟨fun d i q => gapped_fixed (d i q) (g i),
    fun d i q => gapped_fixed (d i q) (fun _ f => (g i _ f).symm)⟩

structure Plot (s : ℝ) (m d : ℕ) (W : Group) (f : Labelling) : Prop where
  geometry : Labels W f
  sep : Separate W
  sizes : ∀ B ∈ W, Dimensions s m d B

structure Situated (s : ℝ) (C : Set Site) (Z Y G : Group) (m : ℕ) (ω : Sample) : Prop where
  sparse : Sparse m Z Y G
  flags : Flags s Z (extreme m) ω
  caps : Caps s Z G m ω
  lit : ∀ B ∈ Y, Ordinary s C m ω B

def FixedCost (s : ℝ) (W Z : Group) (C : Set Site) (m : ℕ) (v : Score) (ω : Sample) :=
  ∀ H ⊆ Z, ∀ ξ, Preserves s W Z H C (extreme m) ω ξ →
    v ω ≤ expFee (H.card * threshold m) * v ξ

theorem Plot.exchange (j : Plot s m d W f) (z : Base s m d) (a : A ∈ W)
    (camp : Z = campus W f A m)
    (h : ∀ᵐ ω ∂law s, v ω ≠ 0 → Situated s C Z Y G m ω ∧ FixedCost s W Z C m v ω)
    (mv : Measurable v) (mp : Measurable p) (hv : (∫⁻ ω, v ω ∂law s) ≠ ∞)
    (l : ∀ᵐ ω ∂law s, v ω ≠ 0 → ∃ x y,
      x ∈ gates s ω A C ∧ y ∈ gates s ω A C ∧ (gates s ω A C).card + 1 < A.card ∧
      ∀ η, Insertion s A C x y d ω η → v ω ≤ p η) :
    (∫⁻ ω, v ω ∂law s) ≤ ENNReal.ofReal (bill m d) * ∫⁻ ω, p ω ∂law s := by
  by_cases b : ∀ᵐ ω ∂law s, v ω = 0
  · rw [lintegral_congr_ae (show v =ᵐ[law s] (fun _ => 0) from b),lintegral_zero]
    exact bot_le
  have q : Sparse m Z Y G := by
    by_contra o
    exact b (h.mono fun ω t => Classical.byContradiction fun w => o (t w).1.sparse)
  subst Z
  have r := j.geometry.geography z A
  have u := j.geometry.margin (A := A) z
  have e : A ∈ campus W f A m := neighbour.mpr ⟨a,by simp [spacing]⟩
  have i : Level m 5000 (campus W f A m).card := ⟨z.two,by positivity,by
    exact_mod_cast r.size⟩
  refine z.exchange r.size (Y := Y) (W₀ := centre W f A m)
    ⟨z.pos,Nat.zero_lt_of_lt z.nat,by unfold threshold;positivity,
      (i.add z.c1).exponential z (by decide),fun _ b _ g => j.sep (u.2.1 b) (u.2.1 g),
      fun _ k => j.sizes _ (u.2.1 k),mv,?_⟩ (r.ready z e q ?_ ?_) mp hv l
  · filter_upwards [h] with ω y w
    obtain ⟨k,b⟩ := y w
    exact ⟨k.flags,fun H a ξ i g t => b H a ξ (preserves u j.sep a k.flags i g t),k.lit⟩
  · exact fun _ w => neighbour.mpr ⟨u.2.1 (neighbour.mp w).1,(neighbour.mp w).2⟩
  exact h.mono fun _ x t => (x t).1.caps

end Budgeting
end Renewal
end Account
end Room
end Trace
end Toth
