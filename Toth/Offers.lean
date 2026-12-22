module

public import Toth.Lottery
public import Toth.Tangle
public import Toth.Contractions
import Mathlib.Tactic.Linarith

/-! Using one- and three-switch transitions to verify the marked exchange test. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Records
namespace Given

open Marks Function

namespace Selection

open ENNReal

open Trace Trace.Room Wiring

variable {D I : Type*} {r : Draw D} {a : Mass D} {s B : ℝ} {A J : Finset Edge}
    {W : Finset Site} {C : Set Site} {x y : Site}

def inner (J : Finset Edge) (W : Finset Site) : Prop :=
  ∀ e ∈ J, e.1 ∈ W ∧ tip e ∈ W

theorem inner.skin (h : inner J W) (s : ℝ) (ω ζ : Sample) (C : Set Site) :
    Skin s W C ω (replace J ω ζ) := by
  apply skin_of_outside
  intro i z hz e k
  have u : e ∉ J := fun j => hz (k.elim (fun a => a.symm ▸ (h _ j).1) (fun a => a.symm ▸ (h _ j).2))
  simp [replace,u]

def RouteChoice (s : ℝ) (ω ξ : Sample) (W : Finset Site) (C : Set Site) (x y : Site) :=
  ∃ (c : Site → ℕ) (keep : Point → Bool),
    Step (unit c) keep (.inl (base x)) (.inl (base y))
      (routes s ω W C c) (routes s ξ W C c) ∨
    ∃ p : Point, Room.port s ω W C p ∧ base x ≠ p ∧ base y ≠ p ∧
      Three (unit c) keep (.inl (base x)) (.inl (base y)) (.inl p)
        (routes s ω W C c) (routes s ξ W C c)

theorem RouteChoice.effect {ω ξ : Sample}
    (g : RouteChoice s ω ξ W C x y) (h : Skin s W C ω ξ)
    (hx : x ∈ W) (hy : y ∈ W) (cx : x ∈ C) (cy : y ∈ C) (k : x ≠ y) :
    Changed s W C (base x) (base y) ω ξ := by
  have px : Room.port s ω W C (base x) := .inl ⟨hx,cx,rfl,rfl⟩
  have py : Room.port s ω W C (base y) := .inl ⟨hy,cy,rfl,rfl⟩
  have e : base x ≠ base y := fun u => k (congrArg Prod.fst u)
  obtain ⟨c,keep,f|⟨p,hp,u,v,b⟩⟩ := g
  · exact single_change h.1 px py e f
  exact three_change h.1 px py hp e u v b

def Works (s : ℝ) (r : Draw D) (a : Mass D) (J : Finset Edge) (W : Finset Site)
    (C : Set Site) (x y : Site) : Prop :=
  ∀ᵐ z ∂pairLaw s, ∀ i j, r z.1 i ≠ 0 → r (replace J z.1 z.2) j ≠ 0 → a z.1 i j ≠ 0 →
    RouteChoice s z.1 (replace J z.1 z.2) W C x y

theorem Works.effect (b : Works s r a J W C x y) (h : inner J W)
    (hx : x ∈ W) (hy : y ∈ W) (cx : x ∈ C) (cy : y ∈ C) (k : x ≠ y) (hs : 0 < s) :
    Implements s x y J W (pay s r J a) := by
  apply changed_implements hx hy cx cy _ hs
  filter_upwards [b] with z hz
  intro u
  obtain ⟨i,j,p,q,m⟩ := active u
  have v := h.skin s z.1 z.2 C
  exact ⟨v,(hz i j p q m).effect v hx hy cx cy k⟩

/-- The radius and the density enter only through their product. -/
def Offer (s : ℝ) (x y : Site) (δ L : ℝ) :=
  ∃ (A J : Finset Edge) (W : Finset Site) (K G : Kernel) (B : ℝ) (R : ℕ),
    GivenPlan s x y A J W K G B ∧
    1 ≤ (∫⁻ z, K z ∂pairLaw s) + ENNReal.ofReal δ ∧ (∀ e ∈ A, e.1 ∈ square R) ∧
    (W.card:ℝ) ≤ L^2 ∧ (2*(2*R:ℕ)+1 : ℝ)*B ≤ L

theorem Balance.offer [Countable D] (g : Balance s r A J a B) (b : Works s r a J W C x y)
    (h : inner J W) (hx : x ∈ W) (hy : y ∈ W) (cx : x ∈ C) (cy : y ∈ C)
    (k : x ≠ y) (hs : 0 < s) (lb : 1 ≤ B) {δ L : ℝ} {R : ℕ}
    (mass : 1 ≤ (∫⁻ ω, ∑' i, ∑' j, a ω i j ∂law s) + ENNReal.ofReal δ)
    (rad : ∀ e ∈ A, e.1 ∈ square R) (size : (W.card:ℝ) ≤ L^2)
    (cost : (2*(2*R:ℕ)+1 : ℝ)*B ≤ L) : Offer s x y δ L :=
  ⟨_,_,_,_,_,_,_,g.plan lb ⟨hx,hy⟩ (b.effect h hx hy cx cy k hs),by rw [g.total];exact mass,
    rad,size,cost⟩

theorem self_offer (s : ℝ) (x : Site) (δ : ℝ) (L : ℝ) (h : 1 ≤ L) : Offer s x x δ L := by
  have p : Plan s x x ∅ {x} (fun _ => 1) 1 := by
    refine ⟨⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,measurable_const,
      ?_,le_rfl,?_,by simp,?_⟩
    · simp [row]
    · simp [row]
    have e (ω ζ : Sample) : replace ∅ ω ζ = ω := by funext i z; simp [replace]
    exact ae_of_all _ fun z _ ξ _ a => by simp [e,switched]
  exact ⟨_,_,_,_,_,_,0,p.given,by simp,by simp,
    by simpa using one_le_pow₀ h (n := 2),by simpa using h⟩


variable {g L t u : ℝ}

theorem Offer.marked (h : Offer s x y (g^2) L) (ht : 1 ≤ t)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (v : L^2 ≤ t * u^2) : Realizes s t x y (g+u) := by
  obtain ⟨A,J,W,K,G,B,R,e,m,r,k,a⟩ := h
  have tp : 0 < t := zero_lt_one.trans_le ht
  have z : L^2*t⁻¹ ≤ u^2 := by rwa [← div_eq_mul_inv,div_le_iff₀ tp,mul_comm (u^2)]
  apply e.realize ht r (sq_nonneg g) m
  · have q := (mul_le_mul_of_nonneg_right k (inv_nonneg.mpr tp.le)).trans z
    exact (add_le_add q (le_refl (g^2))).trans (by nlinarith [mul_nonneg hg hu])
  have cost : (L*Real.sqrt t⁻¹)^2 ≤ u^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact z
  exact (mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg _)).trans
    ((le_of_sq_le_sq cost hu).trans (le_add_of_nonneg_left hg))

open Marks.Bands

def priceBound (b r : ℕ) : ℝ := 2^(r+b*Bands.span r)

theorem cheap {b r j M : ℕ} (hm : b+2 ≤ M) (h : 2*r + 2*M*Bands.span j ≤ j)
    (ht : (2:ℝ)^(j+1) ≤ t) : priceBound b r ^ 2 ≤ t * tinyCost j^2 := by
  have e : r ≤ j := by omega
  have q := Nat.mul_le_mul_left b (span_mono e)
  have u := Nat.mul_le_mul_right (Bands.span j) hm
  rw [Nat.add_mul] at u
  rw [priceBound,tinyCost,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_mul,← pow_add]
  apply le_trans _ ht
  apply pow_le_pow_right₀ (by norm_num)
  rw [Nat.mul_assoc] at h
  omega

def Offers (s : ℝ) (u w b : ℕ) (g : ℕ → ℝ) :=
  ∀ᶠ r in atTop, Dyadic.good s u w r → ∀ x ∈ cell r, ∀ y ∈ cell r, x ≠ y →
    Offer s x y ((g r)^2) (priceBound b r)

theorem Offers.access {u w b M : ℕ} {g : ℕ → ℝ} (h : Offers s u w b g)
    (hg : ∀ r, 0 ≤ g r) (hm : b+2 ≤ M) : Access s u w M g := by
  obtain ⟨n,k⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (3*n)] with j hj
  intro r e q good t ht x hx y hy
  have a : Offer s x y ((g r)^2) (priceBound b r) := by
    by_cases v : x = y
    · subst y
      exact self_offer _ _ _ _ (one_le_pow₀ (by norm_num))
    exact k r (by omega) good x hx y hy v
  exact a.marked ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans ht.1) (hg _)
    (by unfold tinyCost; positivity) (cheap hm q ht.1)

end Selection
end Given
end Records
end Toth
