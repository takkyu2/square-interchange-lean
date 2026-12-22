module

public import Toth.Tags

/-! Price a missing ordinary contact by keeping the second route visible in the repaired sample. -/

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

namespace Tube

open Planar Grid

namespace Passage

open Ear Pace Renewal Renewal.Layout Renewal.KeyEdit Real Filter Course.Bars
variable {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {C A W : Set Site}
  {lab : Site → Site} {p q z : Point} {x y w : Site} {l m n j k i r h d a N M : ℕ}
  {P Q F G R : Route} {H U V : Finset Site} {u t b e : List Point}
  {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {z₀ : Point × Point} {R₀ R₁ : Event} {τ : Survey L}
  {E Y S : Set Sample} {ρ : Measure Sample}

open Billing
variable {I : Type} [Countable I] {f : Sample → I} {j₀ : Phase}
  {E₀ E₁ E₂ E₃ : Point → Set Sample} {α : Type} [Fintype α] {r₀ δ β : ℝ}


def gap (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge) (s : ℝ)
    (n m r : ℕ) (x y : Site) (p q : Point) :=
  {ω ∈ withinCap L σ g s m | ∃ P Q, Starts s ω D {x,y} (owner L σ) p P ∧
    Starts s ω D {x,y} (owner L σ) q Q ∧ p ≠ q ∧ Defect L σ g s n m r ω P Q}

def flagged (s : ℝ) (D : Finset Site) (C : Set Site) (lab : Site → Site)
    (n : ℕ) (p : Point) := {ω | Phase.notice s D C lab n p ω}

theorem flagged_meas : MeasurableSet (flagged s D C lab n p) :=
  (Set.to_countable {R | p ∈ notices D C lab (Balance.disc n) R}).measurableSet.preimage
    (data_meas s D C lab)

theorem gap_fee (v : Layout.Family s g a k N M) (l : 4 ≤ M)
    (d : Venue L σ g s n m) (b : r ≤ 4200) (x y : Site) (p q : Point)
    (o : ∀ ξ, (¬timeZero q → ξ ∈ flagged s D {x,y} (owner L σ) n q) → ξ ∈ Y) :
    mass L σ g s (gap L σ g s n m r x y p q) ≤ expFee (-(g.b:ℝ)) * mass L σ g s Y := by
  let T (i : ℕ) := {ω | Served Bool L σ g s {x,y} (band L n r) p q (g.b+i) Y ω}
  have h : gap L σ g s n m r x y p q ⊆ ⋃ i, T i := by
    rintro ω ⟨t,P,Q,u,j,e,d⟩
    obtain ⟨U,B,i,g₀,_,a,b₀,V,w⟩ := d.actual v t
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le g₀
    refine mem_iUnion.mpr ⟨i,U,B,P,Q,V,false,a,b₀,u,j,e,w,Supplies.visited u j e ?_⟩
    rintro ξ Q' v ⟨z,k,m⟩
    refine o _ (fun t => notices_mem.mpr ⟨t,Q',v,?_⟩)
    exact ((in_band (wins L σ (v.read _ k).mem).label (b₀ _ m)).enlarge b).near k
  have tag : Exterior D (fun _ => ()) :=
    fun _ => by simpa using And.intro (show MeasurableSet (univ : Set Sample) from MeasurableSet.univ) (locked_all (core D))
  have a (i : ℕ) : mass L σ g s (T i) ≤ expFee (-(g.b:ℝ)-1-i) * mass L σ g s Y := by
    refine (repair_fee (α := Bool) v (d.interior b) tag x y p q (by simpa using l)
      (Nat.le_add_right g.b i) ?_).trans (mul_le_mul_of_nonneg_right (expFee_mono ?_) bot_le)
    · intro ω k
      simpa using (show Served Bool L σ g s {x,y} (band L n r) p q (g.b+i) Y ω from k)
    have w : 1 ≤ (g.b:ℝ) := by exact_mod_cast v.ready.tuning.start
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  refine ((measure_mono h).trans (measure_iUnion_le _)).trans ((tsum_le_tsum a).trans ?_)
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_of_nonneg_right ((series_drop _).trans (by rw [sub_add_cancel])) bot_le

namespace Phase

def valid (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ) (x y : Site)
    (p : Point) (ω : Sample) (j₀ : Phase) :=
  ThreeOut s ω D x y p ∧ j₀.guardIn s D lab n x y p ω

def done (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ) (x y : Site)
    (p : Point) (ξ : Sample) (j₀ : Phase) :=
  ThreeOut s ξ D x y p ∧ j₀.guardOut s D lab n x y p ξ

theorem keep (t : j₀.valid s D (owner L σ) n x y p ω)
    (b : Starts s ω D {x,y} (owner L σ) (j₀.dst x p) Q)
    (e : Exchange (unit (owner L σ)) (sight L σ n j₀.radius H) P Q F G)
    (i : Starts s ξ D {x,y} (owner L σ) (j₀.src x y) F)
    (j : Starts s ξ D {x,y} (owner L σ) (j₀.dst x p) G)
    {z : Finset Point → Point → Bool}
    (r : Joins D {x,y} (owner L σ) z (j₀.src x y) (j₀.dst x p)
      (data s D {x,y} (owner L σ) ω) (data s D {x,y} (owner L σ) ξ)) :
    j₀.guardOut s D (owner L σ) n x y p ξ := by
  obtain ⟨t,h⟩ := t
  cases j₀ with
  | inner =>
    obtain ⟨R,v,u⟩ := h
    obtain rfl := b.unique v
    obtain ⟨k,l⟩ := first_turn b u e
    exact ⟨⟨F,i,k⟩,G,j,l⟩
  | middle =>
    obtain ⟨_,R,v,u⟩ := h
    exact ⟨R,r.rest t.right.1 t.left.1 v (t.distinct y) (t.distinct x),u.whole⟩
  | outer => exact notices_mem.mpr ⟨t.nt,G,j,last_turn b e⟩

theorem simple (v : Venue L σ g s n m) (c : Central D n x y)
    (t : j₀.valid s D (owner L σ) n x y p ω)
    (w : ω ∈ withinCap L σ g s m)
    (e : ω ∉ gap L σ g s n m j₀.radius x y (j₀.src x y) (j₀.dst x p))
    (u : ∀ ξ, Turn s D {x,y} (j₀.src x y) (j₀.dst x p) ω ξ →
      j₀.done s D (owner L σ) n x y p ξ → ξ ∈ Y) :
    ScreenMove L σ g s {x,y} (band L n j₀.radius) (j₀.src x y) (j₀.dst x p) Y ω := by
  obtain ⟨a,b,d⟩ := j₀.active c t.1
  obtain ⟨P,i⟩ := a.1.start (owner L σ)
  obtain ⟨Q,j,h⟩ := guards t.2
  rcases v.find j₀.room j₀.placed i (j₀.central c) (a.exits i) h with z|z
  · exact (e ⟨w,P,Q,i,j,d,z⟩).elim
  refine ⟨P,Q,i,j,d,z,?_⟩
  intro F G r ξ i' j' k _
  have l := turn_of_join i.1 j.1 d k
  exact u ξ l ⟨l.trio t.1 a b,keep t j r i' j' k⟩

end Phase

end Passage
end Tube
end Account
end Room
end Trace
end Toth
