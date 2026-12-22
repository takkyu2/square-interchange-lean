module

public import Toth.Reserves

/-! Use the graph of the port map as the resampling record. A return to one of the two cuts needs no exchange. -/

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

open Selection Selection.Quota ProbabilityTheory
variable {I : Type} [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
  {b : Sample → I} {τ₀ : I → I} {J A₀ : Finset Edge} {B δ : ℝ} {r₀ : ℝ≥0∞}


variable {R R' : Log}

def manifest (s : ℝ) (D : Finset Site) (x y : Site) :=
  data s D {x,y} (fun _ => ())

theorem manifest_mem : (p,q) ∈ manifest s D x y ω ↔
    Room.port s ω D {x,y} p ∧ dest s ω D {x,y} p = q := by
  rw [manifest,← book_at,show zone D (fun _ => ()) p = D by simp [zone,area,unit],book_mem]
  exact and_congr_right fun z => z.end_iff.symm

theorem manifest_port (h : x ∈ D) (e : x ∈ C) : Room.port s ω D C (base x) :=
  .inl ⟨h,e,rfl,rfl⟩

def early (D : Finset Site) (x y : Site) (R : Log) :=
  ∃ q : Point, q.1 ∈ D ∧ ((base x,q) ∈ R ∨ (base y,q) ∈ R)

theorem early_turn (D : Finset Site) (x y : Site) (R : Log) :
    early D x y (turn (base x) (base y) R) ↔ early D x y R := by
  simp only [early,turn_mem,Equiv.swap_apply_left,Equiv.swap_apply_right,or_comm]

theorem early_iff (a : x ∈ D) (b : y ∈ D) :
    ¬early D x y (manifest s D x y ω) ↔ Both s ω D x y := by
  have i : Room.port s ω D {x,y} (base x) := manifest_port a (by simp)
  have j : Room.port s ω D {x,y} (base y) := manifest_port b (by simp)
  simp only [early,manifest_mem,i,j,true_and,Both]
  constructor
  · exact fun h => ⟨fun l => h ⟨_,l,.inl rfl⟩,fun l => h ⟨_,l,.inr rfl⟩⟩
  rintro ⟨t,w⟩ ⟨q,d,rfl|rfl⟩
  · exact t d
  exact w d

def redirect (D : Finset Site) (x y : Site) (R : Log) :=
  if early D x y R then R else turn (base x) (base y) R

theorem reroute (D : Finset Site) (x y : Site) : Involutive (redirect D x y) := by
  intro R
  by_cases e : early D x y R
  · simp [redirect,e]
  simp [redirect,e,early_turn,turn_twice]

theorem Turn.edge (h : Turn s D {x,y} (base x) (base y) ω ξ) (a : x ∈ D) (b : y ∈ D) :
    manifest s D x y ξ = turn (base x) (base y) (manifest s D x y ω) := by
  have i : Room.port s ω D {x,y} (base x) := manifest_port a (by simp)
  have j : Room.port s ω D {x,y} (base y) := manifest_port b (by simp)
  ext ⟨p,q⟩
  rw [turn_mem,manifest_mem,manifest_mem,← h.1]
  refine ⟨fun w => ⟨swap_closed i j w.1,(h.2 _ w.1).symm.trans w.2⟩,fun w => ?_⟩
  have t := swap_closed i j w.1
  rw [Equiv.swap_apply_self] at t
  exact ⟨t,(h.2 _ t).trans w.2⟩

theorem label_pair (s : ℝ) (a : x ∈ D) (b : y ∈ D) :
    Labels s D x y (manifest s D x y) (redirect D x y) := by
  intro ω e
  have h : ¬early D x y (manifest s D x y ω) := by
    intro t
    exact e (ite_eq_left t)
  exact ⟨(early_iff a b).mp h,fun ξ k => (k.edge a b).trans (ite_eq_right h).symm⟩

theorem redirected (r : manifest s D x y ξ = redirect D x y (manifest s D x y ω))
    (a : x ∈ D) (b : y ∈ D) (e : x ≠ y)
    (h : ∀ i, Regular (ω i)) (k : ∀ i, Regular (ξ i)) (l : Skin s D {x,y} ω ξ) :
    Effective s D x y ω ξ := by
  by_cases t : early D x y (manifest s D x y ω)
  · rw [redirect,ite_eq_left t] at r
    have j : Waiting D x y (manifest s D x y ω) := by
      by_contra v
      exact (early_iff a b).mpr ((ready a b).mp v) t
    exact ⟨fun _ d => Waiting.marks j l r.symm h k a b e d,
      fun _ _ _ j₁ _ => (Waiting.dormant j h a b).vacuous j₁ a b e⟩
  rw [redirect,ite_eq_right t] at r
  have m : Changed s D {x,y} (base x) (base y) ω ξ := by
    intro p u
    have v := (manifest_mem (x := x) (y := y) (q := dest s ξ D {x,y} p)).mpr ⟨(l.1 p).mp u,rfl⟩
    rw [r,turn_mem,manifest_mem] at v
    exact v.2.symm
  have cx : x ∈ ({x,y} : Set Site) := by simp
  have cy : y ∈ ({x,y} : Set Site) := by simp
  refine ⟨fun _ d => m.on_marks l a b cx cy h k d,fun _ _ _ w j =>
    Marks.Bands.Cover.ordinary w a b ⟨Marks.Bands.Cover.same m l a b cx cy h k ?_⟩ j⟩
  rintro z (f|rfl|rfl) o
  · exact (f o).elim
  · exact cx
  exact cy

def singleMenu (τ₀ : I → I) (u : Injective τ₀) : Menu I Unit 1 1 where
  link i _ j := τ₀ i = j
  entry _ := {()}
  exit _ := {()}
  num _ := by simp
  uniq a b := a.symm.trans b
  back a b := u (a.trans b.symm)

omit [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem single_ready (i : I) (u : Injective τ₀) : (singleMenu τ₀ u).Ready i := by
  have t : () ∈ (singleMenu τ₀ u).choices i :=
    Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,τ₀ i,rfl,Finset.mem_singleton_self _⟩
  exact Finset.card_pos.mpr ⟨_,t⟩

theorem paid (u : Injective τ₀) (h : Measurable b) (l : OnEdges A₀ b)
    (p : 1 ≤ B) (c : Compares s D x y B δ) (e : Labels s D x y b τ₀) :
    1 ≤ (∫⁻ ω, ∑' i, ∑' j,
      (singleMenu τ₀ u).bids s b (core D) (Doubles B) ω i j ∂law s) + ENNReal.ofReal (2*δ) := by
  refine Menu.total h l (failure_meas h) (failure_small h l c p e) (ae_of_all _ fun ω d => ?_)
  apply Menu.filled (single_ready (b ω) u) (by decide)
  intro a _ j r _
  change τ₀ (b ω) = j at r
  subst j
  exact le_of_not_gt (fun k => d (mem_iUnion.mpr ⟨b ω,k,rfl⟩))

def menu (D : Finset Site) (x y : Site) :=
  singleMenu (redirect D x y) (reroute D x y).injective

def tickets (s : ℝ) (D : Finset Site) (x y : Site) (B : ℝ) :=
  (menu D x y).bids s (manifest s D x y) (core D) (Doubles B)

theorem balanced (s : ℝ) (D : Finset Site) (x y : Site) (B : ℝ) :
    Selection.Balance s (Quota.pure (manifest s D x y)) (incident D) (core D)
      (tickets s D x y B) (2*B) :=
  Menu.balance _ _ (by decide) (Finset.filter_subset ..) (location s D _ _) (data_meas ..)
    (by simp [Doubles])

theorem Compares.volume (c : Compares s D x y B δ) (p : 1 ≤ B)
    (a : x ∈ D) (l : y ∈ D) :
    1 ≤ (∫⁻ ω, ∑' i, ∑' j, tickets s D x y B ω i j ∂law s) + ENNReal.ofReal (2*δ) :=
  paid (reroute D x y).injective (data_meas ..) (location s D _ _) p c (label_pair s a l)

theorem ticket_effect (a : x ∈ D) (l : y ∈ D) (e : x ≠ y) (hs : 0 < s) (B : ℝ) :
    let r := Quota.pure (manifest s D x y)
    ∀ᵐ z ∂pairLaw s, ∀ i j, r z.1 i ≠ 0 → r (replace (core D) z.1 z.2) j ≠ 0 →
      tickets s D x y B z.1 i j ≠ 0 →
      Effective s D x y z.1 (replace (core D) z.1 z.2) := by
  intro r
  have mf : MeasurePreserving Prod.fst (pairLaw s) (law s) := measurePreserving_fst
  have u := mf.quasiMeasurePreserving.ae (ae_regular s hs)
  have v := (Refresh.swap_mp s (core D)).quasiMeasurePreserving.ae u
  filter_upwards [u,v] with z hω hξ
  intro i j t b q
  obtain rfl := pure_iff.mp t
  obtain rfl := pure_iff.mp b
  obtain ⟨_,w⟩ := Menu.acts q
  have d : inner (core D) D := fun _ t => core_iff.mp t
  exact redirected (Eq.symm w) a l e hω hξ (d.skin ..)

theorem Compares.offer (c : Compares s D x y B δ) (p : 1 ≤ B)
    (a : x ∈ D) (l : y ∈ D) (e : x ≠ y) (hs : 0 < s)
    {u d : ℝ} {R : ℕ} (loss : 2*δ ≤ d)
    (rad : ∀ e ∈ incident D, e.1 ∈ square R) (size : (D.card:ℝ) ≤ u^2)
    (cost : (2*(2*R:ℕ)+1 : ℝ)*(2*B) ≤ u) : Offer s x y d u := by
  have z := balanced s D x y B
  refine ⟨_,_,_,_,_,_,_,z.plan (by linarith) ⟨a,l⟩ ?_,?_,rad,size,cost⟩
  · filter_upwards [ticket_effect a l e hs B] with w t
    intro h
    obtain ⟨i,j,b,k,q⟩ := Selection.active h
    exact (t _ _ b k q).1
  rw [z.total]
  exact (c.volume p a l).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal loss))

end Passage
end Tube
end Account
end Room
end Trace
end Toth
