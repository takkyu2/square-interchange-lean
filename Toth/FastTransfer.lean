module

public import Toth.ShortRepair

/-! A comparison summed over the free entrance for each pair of sites. Interior repairs and visible switches use the same time factor. -/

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

def riders (s : ℝ) (D : Finset Site) (m n l j : ℕ) (x y : Site) (α : ℝ) : Event :=
  firstAt (base x) (fun p => competing s D m n l j univ α (p,x,y))

def raceSeen (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (n l j : ℕ) (x y : Site) :=
  let c := owner L σ
  Layout.recorded L σ g s {x,y} id
    (Layout.touches c (Layout.visible c Layout.reveal) (race D c n l j x y))

def raceMissed (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (i m n l j R : ℕ) (x y : Site) (α : ℝ) : Event :=
  fun z => (withinCap L σ g s (100*i) ∩ riders s D m n l j x y α z) \
    raceSeen L σ g s n (R*l) (R*(j+l)) x y z

def feasible (L : Lattice k D) (g : Garden.Gauge) (i : ℕ) (T : PairTest) : Tests :=
  fun _ A B H z P Q => T H z P Q ∧ (repairBody L g A B).card ≤ newRooms g * i

theorem feasible_inv (L : Lattice k D) (g : Garden.Gauge) (i : ℕ) {T : PairTest}
    (h : Invariant T) (n : ℕ) (A B : Finset Site) : Invariant (feasible L g i T n A B) := by
  rintro H z P Q ⟨t,k⟩ u κ
  exact ⟨h _ _ _ _ t u κ,k⟩

theorem race_offers (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (n R j : ℕ) (x y : Site) (a : 0 < l) (b : i ≤ l) (d : ℕ) (A B : Finset Site) :
    Offers Bool L σ g s {x,y} J A B d Layout.reveal
      (feasible L g i (race D (owner L σ) n (R*l) (R*(j+l)) x y) d A B)
      (incurred s D n (timeFactor g k R*l) (timeFactor g k R*(j+l)) x y) := by
  rintro z ω P Q V f q _ _ ⟨p,u⟩ _
  exact ⟨Balance.origin_distinct p.1 p.2.1,light_reveal ..,true,race_supplies b a u f q p⟩

theorem race_blocked (v : Layout.Family s g a k N 4) (u : 56*k ≤ m) (r : 0 < m)
    (a : 0 < l) (b : i ≤ l) (t : 1 ≤ α) (h : 8*α ≤ R)
    (j n : ℕ) (x y : Site) (L : Lattice k D) (σ : Site → Fin (k+1)) :
    let μ := Billing.weighted s (selection L σ s g)
    KeyEdit.weight μ (raceMissed L σ g s i m n l j R x y α) ≤ expFee (-(g.b:ℝ)) *
      KeyEdit.weight μ (incurred s D n (timeFactor g k R*l) (timeFactor g k R*(j+l)) x y) := by
  let T := race D (owner L σ) n (R*l) (R*(j+l)) x y
  have f : Compact D (owner L σ) m := fun _ e _ p d =>
    (room_span (area_mem.mpr ⟨e,d⟩) (area_mem.mpr ⟨p,rfl⟩)).trans u
  have w := price_exception (tests := feasible L g i T) (J := footprint (Scores L σ id))
    (R₀ := raceMissed L σ g s i m n l j R x y α)
    (fun d _ => race_offers L σ g s n R j x y a b d) v.ready (pair_cuts _ _ _)
    (by simp : Fintype.card Bool * 2 ≤ 4) admit_reveal
    (feasible_inv _ _ _ (race_inv _ _ _ _ _ _ _)) (incurred_known _ _ _ _ _ _ _)
    MeasurableSet.univ (Billing.locked_all _) v.drops (by
      rintro z ω ⟨⟨o,e⟩,z'⟩
      unfold riders firstAt at e
      split at e
      next k =>
        obtain ⟨_,hw,e⟩ := e
        obtain ⟨P,Q,⟨d,_,_,m',p,q,y',r',l',j',t'⟩,w⟩ :=
          at_offer r a e f (connected_rooms L σ) hw t h
        rw [← k] at p
        have good : T (Layout.hidden L σ g s ω) z P Q := ⟨k,d,m',y',r',l',j',t'⟩
        let mask := Layout.reveal (Layout.hidden L σ g s ω)
        have no : Layout.blocked (owner L σ) Layout.reveal (Layout.hidden L σ g s ω) P Q :=
          fun a => z' ⟨P,Q,p,q,good,a⟩
        obtain ⟨l₁,z₁⟩ := thin (unit (owner L σ)) mask P.letters
        obtain ⟨z₂,p',q'⟩ := w mask _ z₁
        have d' : HiddenContact (owner L σ) Layout.reveal (Layout.hidden L σ g s ω) P Q z₂ :=
          ⟨by_contra fun m => no (z₁.compare.mpr ⟨_,p',by simp [mask,Layout.reveal,m],q'⟩),
            l₁,z₁,p',q'⟩
        exact HiddenContact.submit v.regular p q d' no
          (fun _ _ g => ⟨⟨good,new_bound v o g⟩,fun _ _ => InReach.whole ..⟩)
      contradiction)
  have un (R : Event) : restrictTo univ R = R := funext fun _ => univ_inter _
  rwa [un,un] at w

theorem pay_riders (v : Layout.Family s g a k N 4) (u : 56*k ≤ m) (r : 0 < m)
    (a : 0 < l) (b : i ≤ l) (t : 1 ≤ α) (h : 8*α ≤ R)
    (j n : ℕ) (x y : Site) (L : Lattice k D) (σ : Site → Fin (k+1)) :
    let μ := Billing.weighted s (selection L σ s g)
    KeyEdit.weight μ (restrictTo (withinCap L σ g s (100*i)) (riders s D m n l j x y α)) ≤
      switchFee s g k N * KeyEdit.weight μ
      (incurred s D n (timeFactor g k R*l) (timeFactor g k R*(j+l)) x y) := by
  have p := v.ready
  have z := Layout.ordinary p.time p.lower p.base (pair_cuts _ _ _) p.tuning
    (fun _ _ j => admit_reveal _ _ j) (fun _ _ _ _ => rfl)
    (race_inv _ _ _ _ _ _ _) (incurred_known _ _ _ _ _ _ _)
    (race_settles L σ g s n R j x y a)
  have w := race_blocked v u r a b t h j n x y L σ
  dsimp only [switchFee]
  rw [add_mul]
  refine le_trans ?_ (add_le_add z w)
  refine le_trans (weight_le _ ?_) (weight_add ..)
  intro p ω f
  exact or_iff_not_imp_left.mpr (fun e => ⟨f,e⟩)

theorem grant_sum (L : Lattice k D) (g : Garden.Gauge) (s : ℝ) (m : ℕ) (E : Event) :
    KeyEdit.weight (granted L g s m) E = ∑' τ : Survey L, KeyEdit.weight
      (Billing.weighted s (selection L (Layout.extend τ) s g))
      (restrictTo (withinCap L (Layout.extend τ) g s m) E) := by
  unfold KeyEdit.weight granted
  simp_rw [Measure.sum_apply_of_countable]
  rw [tsum_comm]
  exact tsum_congr fun τ => tsum_congr fun z => (Measure.restrict_apply' Balance.within_meas).trans
    (congrArg _ (inter_comm ..))

theorem summed_riders (v : Layout.Family s g a k N 4) (u : 56*k ≤ m) (r : 0 < m)
    (d : 0 < l) (b : i ≤ l) (t : 1 ≤ α) (h : 8*α ≤ R)
    (j n : ℕ) (x y : Site) (L : Lattice k D) :
    (∑' p, granted L g s (100*i) (competing s D m n l j univ α (p,x,y))) ≤
      expFee ((a:ℝ)^53) * ∑' p, law s (bill s D n (timeFactor g k R*l) (timeFactor g k R*(j+l)) (p,x,y)) := by
  rw [← weight_first _ (base x)]
  change KeyEdit.weight _ (riders s D m n l j x y α) ≤ _
  refine le_trans ?_ (mul_le_mul v.switch_le (incurred_lim _ _ _ _ _ _ _) bot_le bot_le)
  rw [grant_sum,count_survey L s g,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun _ => pay_riders v u r d b t h j n x y L _

end Sprint
end Tube
end Account
end Room
end Trace
end Toth
