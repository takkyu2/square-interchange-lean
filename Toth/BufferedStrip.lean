module

public import Toth.SurveyJob
public import Toth.AnnularPrices

/-! The two annular exchanges use different visible strips. A thickened inner radius leaves the outer route intact. -/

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

open Renewal Renewal.Layout Renewal.KeyEdit Real Filter

namespace Balance

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site}
  {k n a N M m i h : ℕ} {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {μ : I → Measure Sample} {X Y Z : I → Set Sample} {P Q R : I → Event}
  {B : Sample → ℝ} {b c r δ ε κ t : ℝ}

open Ear Seal
variable {A C W : Set Site} {x y : Site} {S : Set Sample} {lab : Site → Site}
  {T T' : PairTest} {R₀ R₁ : Event} {p q : Point} {sw : Bool}
  {F G : Route} {z : Point × Point} {H : Finset Site}

variable {U V : Survey L → Set Sample} {E : Survey L → Event} {d : ℝ}

open Course.Bars
variable {r₀ m₀ b₀ l j : ℕ} {l₀ : List Point} {U₀ : Set Site}


theorem widen_rim (f : Rim U₀ r₀ m₀) (h : m₀ ≤ b₀) : Rim U₀ r₀ b₀ := by
  obtain ⟨a,b,c,d,v,w,x,y⟩ := f
  have g (T : Set Site) : U₀ ∩ square m₀ ∩ T ⊆ U₀ ∩ square b₀ ∩ T :=
    fun _ z => ⟨⟨z.1.1,square_mono h z.1.2⟩,z.2⟩
  exact ⟨a,b,c,d,v.mono (g _),w.mono (g _),x.mono (g _),y.mono (g _)⟩

theorem widen_turns (t : Narrow D lab m₀ j) (h : m ≤ m₀)
    (k : p ∈ entrants s D C r₀ m b₀ j ω) :
    Returner s ω D C lab r₀ m₀ b₀ p := by
  obtain ⟨v,a,rfl⟩ := Finset.mem_image.mp k
  obtain ⟨e,u,l,z,d,x,w,L,g,f,c⟩ := Finset.mem_filter.mp a
  exact t.turns (Finset.mem_filter.mpr
    ⟨e,u,l,z,d,x,w,L,g,f,widen_rim c.1 h,c.2⟩)

theorem rings_move (t : Rings (unit lab) (region D lab) r₀ m₀ b₀ l₀)
    (u : Pace.Key) (κ : Rename) :
    Rings (unit lab) (region D lab) r₀ m₀ b₀ (l₀.map (KeyEdit.move u κ)) := by
  refine ⟨by rw [touched_move];exact t.center,?_,?_⟩
  · obtain ⟨l,r,h,j,g⟩ := t.first
    refine ⟨l.map (KeyEdit.move u κ),r.map (KeyEdit.move u κ),by rw [h,List.map_append],?_⟩
    simpa only [Near,touched_move] using And.intro j g
  obtain ⟨l,r,h,j,g⟩ := t.last
  refine ⟨l.map (KeyEdit.move u κ),r.map (KeyEdit.move u κ),by rw [h,List.map_append],?_⟩
  simpa only [Near,touched_move] using And.intro j g

def centerBand (L : Lattice k D) (n : ℕ) := {p | L.anchor p ∈ square (630*n)}

def outerBand (L : Lattice k D) (n : ℕ) :=
  {p | L.anchor p ∈ square (4200*n) ∧ L.anchor p ∉ square (4*n)}

def disc (n : ℕ) : Set Site := square (4200*n)

theorem center_allowed (L : Lattice k D) (n : ℕ) :
    Allowed L (centerBand L n) (disc n) :=
  fun _ _ h => square_mono (by omega : 630*n ≤ 4200*n) h

theorem swept (j : 56*k ≤ n) (w : reachCap k m ≤ n) (d : y ∈ region D (owner L σ) x)
    {u : Site} (e : span (L.anchor x) (L.anchor u) ≤ reachCap k m) :
    span y (L.anchor u) ≤ 2*n :=
  (span_triangle ..).trans ((Nat.add_le_add (near_bound d) (e.trans w)).trans (by omega))

theorem center_buffer (j : 56*k ≤ n) (w : reachCap k m ≤ n)
    (d : y ∈ region D (owner L σ) x) (b : y ∈ square (600*n)) :
    Buffered L (centerBand L n) m x := by
  intro p _ h
  have t := swept j w d h
  unfold span at t
  rw [square_iff] at b
  exact square_iff.mpr (by omega)

theorem outer_buffer (j : 56*k ≤ n) (w : reachCap k m ≤ n)
    (d : y ∈ region D (owner L σ) x) (b : y ∈ square (4096*n)) (r : y ∉ square (64*n)) :
    Buffered L (outerBand L n) m x := by
  intro p _ h
  have t := swept j w d h
  unfold span at t
  rw [square_iff] at b r
  change L.anchor p ∈ square (4200*n) ∧ L.anchor p ∉ square (4*n)
  rw [square_iff,square_iff]
  omega

def sight (L : Lattice k D) (σ : Site → Fin (k+1)) (A : Set Site) (H : Finset Site) :=
  fun _ : Finset Point => Layout.visible (owner L σ) (Layout.screen A) H

theorem local_sight (σ : Site → Fin (k+1)) (H : Finset Site)
    (h : ∀ u ∈ A, L.anchor u ∈ square m) : localizes D (owner L σ) (sight L σ A H) m := by
  intro E x _ e d
  exact ⟨_,seated (wins L σ e).label,h _ (of_decide_eq_true d).1⟩

theorem avoids_outer (L : Lattice k D) (σ : Site → Fin (k+1)) (H : Finset Site)
    (j : 56*k ≤ n) (s : ℝ) (ω : Sample) :
    avoids s ω D (owner L σ) (sight L σ (outerBand L n) H) n := by
  intro x e f y
  have d : L.anchor (owner L σ x.1) ∉ square (4*n) :=
    (show owner L σ x.1 ∈ outerBand L n from (of_decide_eq_true f).1).2
  have t := near_bound (show x.1 ∈ Layout.room L σ (owner L σ x.1) from area_mem.mpr ⟨e.mem,rfl⟩)
  unfold span at t
  rw [square_iff] at d y
  omega

theorem fine {L : Lattice k (arena n)} (j : 56*k ≤ n) (σ : Site → Fin (k+1)) :
    Fine n (owner L σ) :=
  fun _ u _ v e => (room_span (area_mem.mpr ⟨u,e⟩) (area_mem.mpr ⟨v,rfl⟩)).trans j

theorem inset_disc {L : Lattice k (arena n)} (j : 56*k ≤ n) (σ : Site → Fin (k+1)) :
    Inset (arena n) (owner L σ) (disc n) n := by
  have w := L.pos
  have t : Depth (arena n) (owner L σ) (4200*n) (4201*n) n :=
    ⟨(fine (L := L) j σ).narrow (by omega),square_mono (by unfold extent;omega)⟩
  intro g h x u y v e p
  exact t.distance h (t.1 x y u v e p)

end Balance
end Tube
end Account
end Room
end Trace
end Toth
