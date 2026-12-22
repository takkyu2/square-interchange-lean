module

public import Toth.OuterMask
public import Toth.Provide

/-! A three-swap offer using only interior tiles, with both inner and outer masks. -/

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

open Planar

variable {X Y : Site} {u : Point} {keep : Point → Bool}
  {P Q G G' P' Q' : Route} {f : Point → Point ⊕ Point} {n N : ℕ}


variable {r m b : ℕ}

structure Band (D : Finset Site) (c : Site → I) (keep : Point → Bool) (r m b : ℕ) :
    Prop where
  net : Network (region D c)
  unseen : ∀ p : Point, p.1 ∈ D → keep p = false → region D c (unit c p) ⊆ hidden r b
  nested : m ≤ b
  inner : ↑(square m) ⊆ (D : Set Site)
  outer : ↑(square b) ⊆ (D : Set Site)

theorem Band.hidden (j : Band D c keep r m b) (h : Starts s ω D C c p G) :
    Exposed (unit c) (region D c) keep r b G.letters :=
  fun i a => j.unseen i (h.read i a).mem

theorem Band.supply (j : Band D c keep r m b)
    (Xr : X ∈ square r) (Yr : Y ∈ square r) (hx : X ∈ D) (hy : Y ∈ D) (ne : X ≠ Y)
    (e : Both s ω D X Y) {F : Finset Point} (k : n ≤ F.card)
    (h : ∀ u ∈ F, Returner s ω D {X,Y} c r m b u)
    (l : (detect D {X,Y} c b (data s D {X,Y} c ω)).card ≤ N) :
    Supply s D c keep X Y (detect D {X,Y} c b) n (N+1) (data s D {X,Y} c ω) := by
  have px : Room.port s ω D {X,Y} (base X) := .inl ⟨hx,by simp [base],rfl,rfl⟩
  have py : Room.port s ω D {X,Y} (base Y) := .inl ⟨hy,by simp [base],rfl,rfl⟩
  obtain ⟨P,hp⟩ := px.start c
  obtain ⟨Q,hq⟩ := py.start c
  right
  refine ⟨F,k,?_⟩
  intro u hu
  obtain ⟨ht,G,hg,out,t⟩ := h _ hu
  obtain ⟨_,_,_,ch,v⟩ := t.annular j.nested j.net (area_partition D c) hp.thread hq.thread hg.thread
    Xr Yr (fun k => e.1 (j.inner (hp.end_eq ▸ k))) (fun k => out (j.outer k))
    (fun k => e.2 (j.outer (hq.end_eq ▸ k))) (j.hidden hp) (j.hidden hq) (j.hidden hg)
  exact use_relay hp hq ne hg ht ch v l



open Grid Real

variable {h a v : ℕ}

structure Indoor (D : Finset Site) (c : Site → I) (keep : Point → Bool)
    (r m b d u a : ℕ) : Prop where
  space : Band D c keep r m b
  tight : Narrow D c m d
  depth : Depth D c b u a

theorem simultaneous_inside (s : ℝ) (Xr : X ∈ square r) (Yr : Y ∈ square r)
    (hx : X ∈ D) (hy : Y ∈ D) (ne : X ≠ Y)
    (ha : 0 < a) (sub : D ⊆ square (h*a))
    (lo : (4*n:ℝ) ≤ ∫ ω, abundance s D {X,Y} r m b d ω ∂law s)
    (hi : 4 * (Grid.factor h * conductance s a) ≤ N) :
    ∃ E : Set Sample, MeasurableSet E ∧ (law s).real E ≤ expense n N ∧
      ∀ ω ∉ E, Both s ω D X Y → ∀ (c : Site → I) keep u,
        Indoor D c keep r m b d u a →
        Supply s D c keep X Y (detect D {X,Y} c b) n (N+1) (data s D {X,Y} c ω) := by
  let f := abundance s D {X,Y} r m b d
  let g := farCount s D (incident D) a univ
  have e : Concentrated (law s) f := abundance_concentrated ..
  have v : Concentrated (law s) g := far_concentrated ..
  have j : 4 * (∫ ω, g ω ∂law s) ≤ N := (mul_le_mul_of_nonneg_left
    (far_mean s (incident D) (show (D : Set Site) ⊆ (square (h*a) : Set Site) from sub) ha)
    (by norm_num : (0:ℝ) ≤ 4)).trans hi
  let E := {ω | f ω ≤ (4*n:ℝ)/4}
  let F := {ω | (N:ℝ) ≤ g ω}
  refine ⟨E ∪ F,(measurableSet_le e.meas measurable_const).union
    (measurableSet_le measurable_const v.meas),
    (measureReal_union_le E F).trans (add_le_add (e.lower lo) (v.upper j)),?_⟩
  intro ω k e c keep u t
  have x : ¬ f ω ≤ (4*n:ℝ)/4 := fun h => k (.inl h)
  have y : ¬ (N:ℝ) ≤ g ω := fun h => k (.inr h)
  refine t.space.supply Xr Yr hx hy ne e (F := entrants s D {X,Y} r m b d ω) ?_ ?_ ?_
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [entrants_card]
    unfold f at x
    linarith
  · intro z hz
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
    exact t.tight.turns hg
  exact Nat.cast_le.mp ((t.depth.bound s ω {X,Y}).trans (not_le.mp y).le)

end Account
end Room
end Trace
end Toth
