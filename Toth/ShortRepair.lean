module

public import Toth.RepairTravel
public import Toth.ShortConnection

/-! The exceptional fast exchange has an explicit allowance for new rooms. The clock cap applies to the repair and the exterior work together. -/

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

namespace Sprint

open Ear Pace Renewal Renewal.Layout Renewal.KeyEdit
variable {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {C : Set Site}
  {lab : Site → Site} {p q z : Point} {x y w : Site} {l m n j k i r h d a N M : ℕ}
  {P Q F G : Route} {v : Choice} {A B H U V : Finset Site} {u t b e : List Point}
  {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {z₀ : Point × Point} {R₀ R₁ : Event} {τ : Survey L}


open Real Filter
variable {d₀ j₀ l₀ R T : ℕ} {δ α β : ℝ} {S : Set Sample} {J : Finset Edge}

def newRooms (g : Garden.Gauge) := 100 * (4*g.w+17)^2

def timeFactor (g : Garden.Gauge) (k R : ℕ) :=
  (R+newRooms g)*Balance.volumeUnit k+1

theorem timeFactor_pos (g : Garden.Gauge) (k R : ℕ) : 1 ≤ timeFactor g k R :=
  Nat.le_add_left _ _

theorem repair_extra (a : 0 < l) (b : i ≤ l) (c : U.card ≤ newRooms g * i) (d : m ≤ R*l) :
    (m+U.card)*Balance.volumeUnit k+1 ≤ timeFactor g k R * l := by
  have t := c.trans (Nat.mul_le_mul_left _ b)
  refine inflated le_rfl a ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add d t

theorem new_bound (v : Layout.Family s g a k N M) (u : ω ∈ withinCap L σ g s (100*i))
    (b : Garden.repair g L.labels (information L σ g s ω) x A B) :
    (repairBody L g A B).card ≤ newRooms g * i := by
  have t := (b.extent_le v.regular (withinCap.limit u v.regular b).le).trans (v.allow_le _)
  exact (region_card v.regular _ _ _).trans ((Nat.mul_le_mul_right _ t).trans
    (by unfold newRooms;exact (Nat.mul_right_comm ..).le))

def race (D : Finset Site) (lab : Site → Site) (n l j : ℕ) (x y : Site) : PairTest :=
  fun _ z P Q => z.1 = base x ∧ ¬timeZero z.2 ∧ y ∈ D ∧
    P.terminal = base y ∧ Q.terminal.1 ∉ D ∧
    (∀ z ∈ P.letters, ∀ u ∈ zone D lab z, Deep D n u) ∧
    P.letters.length + Q.letters.length ≤ j ∧ Q.letters.length ≤ l

theorem race_inv (D : Finset Site) (lab : Site → Site) (n l j : ℕ) (x y : Site) :
    Invariant (race D lab n l j x y) := by
  rintro H z P Q ⟨e,d,w,b,t,p,f,l⟩ u κ
  simp only [race,transform,rewire,Prod.map_fst,Prod.map_snd,e,b,KeyEdit.zero,List.length_map]
  refine ⟨rfl,d,w,rfl,t,?_,f,l⟩
  intro z y
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp y
  exact p z m

def result (s : ℝ) (D : Finset Site) (n l j : ℕ) (x y : Site) (p : Point) :=
  toMeasurable (law s) {ω | (∀ i, Injective (Slots.time (ω i))) → ω ∈ bill s D n l j (p,x,y)}

def incurred (s : ℝ) (D : Finset Site) (n l j : ℕ) (x y : Site) :=
  firstAt (base x) (result s D n l j x y)

theorem incurred_known (s : ℝ) (D : Finset Site) (n l j : ℕ) (x y : Site) :
    Known (incurred s D n l j x y) :=
  known_first _ _ (fun _ => measurableSet_toMeasurable ..)

theorem incurred_lim (s : ℝ) (D : Finset Site) (n l j : ℕ) (x y : Site) :
    KeyEdit.weight (law s) (incurred s D n l j x y) ≤
      ∑' p, law s (bill s D n l j (p,x,y)) := by
  rw [incurred,weight_first]
  refine tsum_le_tsum fun p => ?_
  rw [result,measure_toMeasurable]
  apply measure_mono_ae
  filter_upwards [Reversal.no_ties s] with ω h e
  exact e h

theorem paid_result (e : z₀.1 = base x)
    (t : (∀ i, Injective (Slots.time (ω i))) → ω ∈ bill s D n l j (z₀.2,x,y)) :
    ω ∈ incurred s D n l j x y z₀ := by
  rw [incurred,firstAt,ite_eq_left e]
  exact subset_toMeasurable _ _ t

theorem race_settles (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (n R j : ℕ) (x y : Site) (a : 0 < l) :
    let lab := owner L σ
    Settles L σ g s {x,y} (Layout.visible lab Layout.reveal)
      (race D lab n (R*l) (R*(j+l)) x y)
      (incurred s D n (timeFactor g k R*l) (timeFactor g k R*(j+l)) x y) := by
  dsimp only
  rintro z ω P Q f q ⟨e,d,w,b,t,p,h,r⟩
  refine ⟨Balance.origin_distinct e d,?_⟩
  intro F G m ξ v u _ _
  apply paid_result e
  intro e'
  rw [e] at v
  have z : R*Balance.volumeUnit k+1 ≤ timeFactor g k R :=
    Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  exact exchange_bill e' (Balance.zone_bound _ _) m b t w d v u p
    (inflated z (by omega) h) (inflated z a r)

theorem race_supplies (i₀ : i ≤ l) (a : 0 < l) (u : U.card ≤ newRooms g * i)
    (f : Starts s ω D {x,y} (owner L σ) z₀.1 P) (q : Starts s ω D {x,y} (owner L σ) z₀.2 Q)
    (b : race D (owner L σ) n (R*l) (R*(j+l)) x y A z₀ P Q) :
    Supplies Bool L σ g s {x,y} U P Q true
      (incurred s D n (timeFactor g k R*l) (timeFactor g k R*(j+l)) x y z₀) ω := by
  obtain ⟨e,d,w,h,t,p,m,r⟩ := b
  have ne := Balance.origin_distinct e d
  intro a₁ b₁ z a₂ b₂ y' f₁ f₂
  refine ⟨_,_,fun _ => unit (owner L σ) z,Target.requested whole_precinct f q ne f₁ f₂ true,
    fun _ => affected_le f₁.atHead,fun η j₁ => ⟨j₁,?_⟩⟩
  intro ξ j₂ _ v
  apply paid_result e
  intro z'
  have eq := count_gates (j₁.outer.compose (reported_outer j₂.1)) {x,y}
  have hp := mem_gates.mp (eq.ge (mem_gates.mpr f.1))
  have hq := mem_gates.mp (eq.ge (mem_gates.mpr q.1))
  rw [e] at hp
  rw [recordsAt,read_map] at v
  exact pieces_bill (fun _ => affected_le) z' (Layout.upper L σ) hp hq
    (f.2.2.trans (congrArg Sum.inl e)) q.2.2 h t w d p
    (by rw [← Nat.add_assoc];exact repair_extra (by omega) (by omega) u m)
    (repair_extra a i₀ u r) v

end Sprint
end Tube
end Account
end Room
end Trace
end Toth
