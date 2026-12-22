module

public import Toth.BufferedStrip

/-! The visible switches first preserve an outer ring, then close a path which crosses the smaller square. -/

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


def pivot (D : Finset Site) (lab : Site → Site) (n : ℕ) : PairTest :=
  fun _ z _ Q => z.1 = Seal.origin ∧ ¬timeZero z.2 ∧ Q.terminal.1 ∉ D ∧
    Rings (unit lab) (region D lab) (64*n) (630*n) (4096*n) Q.letters

def midway (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ) :=
  middle s D lab (64*n) (4096*n)

def stops (s : ℝ) (n l : ℕ) := reaches s n \ reaches s l

theorem midway_meas (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ) :
    MeasurableSet (midway s D lab n) := by
  apply countable_event (data_meas s D cut lab)
  rintro ω ⟨P,k,e,t⟩ ξ u
  exact ⟨P,read_starts k u,e,t⟩

theorem stops_meas (s : ℝ) (n l : ℕ) : MeasurableSet (stops s n l) :=
  (measurable_reaches ..).diff (measurable_reaches ..)

theorem pivot_inv (D : Finset Site) (lab : Site → Site) (n : ℕ) :
    Invariant (pivot D lab n) := by
  rintro H z P Q ⟨e,d,t,f⟩ u κ
  simp only [pivot,transform,rewire,Prod.map_fst,Prod.map_snd,e,Seal.origin,KeyEdit.zero]
  exact ⟨rfl,d,t,rings_move f _ _⟩

theorem pivot_settles (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (n : ℕ) :
    let c := owner L σ
    Settles L σ g s cut (Layout.visible c (Layout.screen (centerBand L n)))
      (pivot D c n) (register false Seal.origin s D cut c (disc n) (midway s D c n)) := by
  dsimp only
  rintro z ω P Q i j ⟨e,d,t,f⟩
  refine ⟨origin_distinct (x := 0) e d,?_⟩
  intro P' Q' u ξ h b _ _
  have y := local_sight (L := L) (A := centerBand L n) (m := 630*n) σ
    (Layout.hidden L σ g s ω) (fun _ h => h)
  obtain ⟨r,v,x,w⟩ := retained j f y u
  rw [e] at h
  exact ⟨⟨_,h,fun a => t (u.exits.1 ▸ a),r⟩,z.2,
    notices_mem.mpr ⟨d,Q',b,v,x,square_mono (by omega : 630*n ≤ 4200*n) w⟩,Prod.ext e rfl⟩

theorem close_settles (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (j₀ : 56*k ≤ n) (h₀ : D ⊆ square (l-1)) :
    let c := owner L σ
    Settles L σ g s cut (Layout.visible c (Layout.screen (outerBand L n))) (arriving 0 0)
      (register true Seal.origin s D cut c (disc n) (stops s n l)) := by
  dsimp only
  rintro z ω P Q i j ⟨e,d,t⟩
  refine ⟨arriving_distinct e d,?_⟩
  intro P' Q' u ξ h b _ _
  have y := local_sight (L := L) (A := outerBand L n) (m := 4200*n) σ
    (Layout.hidden L σ g s ω) (fun _ h => h.1)
  rw [e] at j b
  obtain ⟨⟨a,q,g'⟩,v⟩ := reverse_lead j i y (avoids_outer _ _ _ j₀ s ω) u
  exact ⟨returned b (u.exits.2.trans t) q g' h₀,z.1,
    notices_mem.mpr ⟨d,P',h,v⟩,Prod.ext rfl e⟩

theorem cut_few (H : Renewal.Group) : FewCuts cut H := by
  simpa [cut] using pair_cuts 0 0 H

theorem invisible {x y : Site} (b : Buffered L A m x) (e : y ∈ region D (owner L σ) x)
    (d : Layout.screen A H x = false) : x ∈ H := by
  have a := b x (occupant.mp (show y ∈ Layout.room L σ x from e)).2.label (by simp [span])
  by_contra w
  simp [Layout.screen,a,w] at d

theorem pivot_input (j : 56*k ≤ n) (w : reachCap k m ≤ n) (t : D ⊆ square (l-1))
    (h : square (600*n) ⊆ D) (d : ω ∈ withinCap L σ g s m) (a : ω ∈ reaches s l)
    (f : Starts s ω D cut (owner L σ) Seal.origin F)
    (b : Returner s ω D cut (owner L σ) (64*n) (600*n) (4096*n) p)
    (c : Returner s ω D cut (owner L σ) (64*n) (630*n) (4096*n) p) :
    ω ∈ input L σ g s cut (centerBand L n) m (origin 0)
      (standard L σ g s cut (centerBand L n) (pivot D (owner L σ) n)) (Seal.origin,p) := by
  obtain ⟨e,Q,q,y,u⟩ := b
  obtain ⟨_,Q',q',_,v⟩ := c
  obtain rfl := q.unique q'
  let V := Layout.screen (centerBand L n)
  let H := Layout.hidden L σ g s ω
  by_cases z : Layout.blocked (owner L σ) V H F Q
  · obtain ⟨l',r⟩ := thin (unit (owner L σ)) (V H) F.letters
    have x : Seal.origin.1 ∈ square (64*n) := by simp [Seal.origin,base,square_iff]
    obtain ⟨p,b₁,o,b₂,y,u,v,_⟩ :=
      r.counted f.thread u.center (connected_rooms L σ) (area_partition _ _) x
        (fun l => leaving f t a (h l)) z
    have k := center_buffer j w u v
    exact .inl ⟨d,F,Q,f,q,⟨rfl,e⟩,z,p,⟨invisible k u o,l',r,b₁,b₂⟩,k⟩
  exact .inr ⟨F,Q,f,q,⟨rfl,e,y,v⟩,not_not.mp z⟩

theorem close_input (j : 56*k ≤ n) (w : reachCap k m ≤ n) (t : square (4096*n+1) ⊆ D)
    (d : ω ∈ withinCap L σ g s m)
    (f : Starts s ω D cut (owner L σ) p F) (e : ¬timeZero p) (y : F.terminal = Seal.origin)
    (q : Starts s ω D cut (owner L σ) Seal.origin G)
    (u : Rim (touched (unit (owner L σ)) (region D (owner L σ)) G.letters) (64*n) (4096*n)) :
    ω ∈ input L σ g s cut (outerBand L n) m (arriving 0 0)
      (standard L σ g s cut (outerBand L n) (arriving 0 0)) (p,Seal.origin) := by
  let V := Layout.screen (outerBand L n)
  let H := Layout.hidden L σ g s ω
  by_cases z : Layout.blocked (owner L σ) V H F G
  · obtain ⟨l',r⟩ := thin (unit (owner L σ)) (V H) F.letters
    have x : F.terminal.1 ∈ square (64*n) := by simp [y,Seal.origin,base,square_iff]
    have a := boundary_far t f.1 e
    let W := insert F.terminal.1 (insert p.1 (touched (unit (owner L σ)) (region D (owner L σ)) l'))
    have l := (r.thread f.thread).walk (connected_rooms L σ) (V := W) (empty_subset _)
      (fun _ m => .inr (.inr m)) (.inr (.inl rfl)) (.inl rfl)
    obtain ⟨z',⟨⟨⟨i,m,g⟩,l'₁⟩,o⟩,k'⟩ := u.blocks x a l.flip
    rcases k' with rfl|rfl|⟨i',h,c⟩
    · contradiction
    · contradiction
    obtain rfl := area_partition D (owner L σ) _ _ _ g c
    have b := outer_buffer j w g l'₁ o
    have k : V H i = false := Bool.eq_false_iff.mpr fun t => z (r.compare.mpr ⟨_,h,t,m⟩)
    exact .inl ⟨d,F,G,f,q,⟨rfl,e,y⟩,z,i,⟨invisible b g k,l',r,h,m⟩,b⟩
  exact .inr ⟨F,G,f,q,⟨rfl,e,y⟩,not_not.mp z⟩

end Balance
end Tube
end Account
end Room
end Trace
end Toth
