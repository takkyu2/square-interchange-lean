module

public import Toth.TicketCount
public import Toth.Collar

/-! Move a short internal arm and its two marked windows to any position and any of four orientations. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {U W C H : Set Site}
    {c : Site → I} {p q z u : Point} {x y a b : Site} {l m n j k i r h : ℕ}
    {P Q F G : Route} {d : Dir} {v : Choice}


open Course.Bars.Post Marks Marks.Arms Divider
variable {w : Site × Dir} {σ : Site → Site} {τ : Point → Point} {α t Z : ℝ}


theorem lift_leg (e : Lifts s ω ζ σ τ) (f : Injective σ)
    (a : Leg s ω p q) : Leg s ζ (τ p) (τ q) := by
  induction a with
  | last h => exact .last (e.step _ _ h)
  | head h z _ ih => exact .head (e.step _ _ h) (fun j => z ((holds e f h.valid).mp j)) ih

theorem translate_action (e : Lifts s ω ζ σ τ) (f : Injective σ)
    (u : ∀ i, Regular (ω i)) (v : ∀ i, Regular (ζ i)) :
    Semiconj σ (plane s ω) (plane s ζ) := by
  intro x
  have h := lift_leg e f (period_leg u s x)
  rw [lift_base e f,lift_base e f] at h
  exact h.unique (period_leg v _ _)

theorem relocate (hs : 0 < s) (e : Motion s σ) (f : Injective σ) (b : MapsTo σ U W)
    (x y : Site) (j : ℕ) :
    (law s).real {ω | connects (plane s ω) U j x y} ≤
      (law s).real {ω | connects (plane s ω) W j (σ x) (σ y)} := by
  obtain ⟨τ,r,_,g,h⟩ := e
  rw [← g.measureReal_preimage (connects_meas ..).setOf.nullMeasurableSet]
  apply real_mono_ae
  filter_upwards [h,g.quasiMeasurePreserving.ae (ae_regular s hs),ae_regular s hs] with ω a l t
  rintro ⟨i,b₁,b₂,b₃,b₄⟩
  have q := translate_action a f l t
  refine ⟨i,b₁,?_,?_,?_⟩
  · intro n m
    rw [← q.iterate_right (n+1) x]
    exact fun u => b₂ _ m (f u)
  · rw [← q.iterate_right (i+1) x,b₃]
  intro v hv
  obtain ⟨n,k,rfl⟩ := mem_middle.mp hv
  rw [← q.iterate_right (n+1) x]
  exact b (b₄ (mem_middle.mpr ⟨_,k,rfl⟩))

def position (w : Site × Dir) (m : ℕ) (x : Site) :=
  Frame.site w.2 true (x + (5500*(m:ℤ),0)) + w.1

def room (w : Site × Dir) (m : ℕ) := (position w m) '' (arena m : Set Site)

def window (w : Site × Dir) (m : ℕ) (a : Site) :=
  (square m).image (fun x => position w m (x+a))

def first (m : ℕ) (w : Site × Dir) := window w m (floor m)
def last (m : ℕ) (w : Site × Dir) := window w m (ceiling m)

theorem motion (s : ℝ) (w : Site × Dir) (m : ℕ) : Motion s (position w m) :=
  (slide s w.1).comp ((rotate s w.2 true).comp (slide _ _))

theorem inject (w : Site × Dir) (m : ℕ) : Injective (position w m) := by
  intro x y h
  exact add_right_cancel ((Frame.site w.2 true).injective (add_right_cancel h))

theorem window_card (w : Site × Dir) (m : ℕ) (a : Site) :
    (window w m a).card = (2*m+1)^2 := by
  exact (Finset.card_image_of_injective _ ((inject w m).comp (add_left_injective a))).trans
    (square_card _)

theorem window_member (e : x ∈ window w m a) :
    ∃ y ∈ around a (64*m), x = position w m y := by
  obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp e
  exact ⟨z+a,by simpa [around] using square_mono (show m ≤ 64*m by omega) h,rfl⟩

theorem endpoints (g : 0 < m) (e : x ∈ first m w) (b : y ∈ last m w) :
    x ∈ room w m ∧ y ∈ room w m ∧ x ≠ y := by
  obtain ⟨x₀,h,rfl⟩ := window_member e
  obtain ⟨y₀,t,rfl⟩ := window_member b
  have a : Windows m x₀ y₀ := ⟨h,t⟩
  have z := a.inside g
  exact ⟨mem_image_of_mem _ z.1,mem_image_of_mem _ z.2,fun r => a.ne g (inject w m r)⟩

theorem place_lower (hs : 0 < s)
    (h : ∀ x y, Windows m x y → α ≤ (law s).real (connection s (arena m) j x y))
    (w : Site × Dir) (x : Site) (a : x ∈ first m w) (y : Site) (b : y ∈ last m w) :
    α ≤ (law s).real {ω | connects (plane s ω) (room w m) j x y} := by
  obtain ⟨x₀,p,rfl⟩ := window_member a
  obtain ⟨y₀,q,rfl⟩ := window_member b
  exact (h x₀ y₀ ⟨p,q⟩).trans (relocate hs (motion s w m) (inject w m)
    (W := room w m) (mapsTo_image _ _) _ _ _)


open Real

def anchor (m : ℕ) (x : Site) : Site := (x.1*m,x.2*m)

def placements (m r : ℕ) : Finset (Site × Dir) :=
  ((square (3*r)).image (anchor m)) ×ˢ Finset.univ

theorem placement_bound (m : ℕ) (hr : 0 < r) :
    ((placements m r).card:ℝ) ≤ 196 * r^2 := by
  rw [placements,Finset.card_product]
  have d : (Finset.univ : Finset Dir).card = 4 := by decide
  rw [d]
  have i := Finset.card_image_le (s := square (3*r)) (f := anchor m)
  rw [square_card] at i
  apply (Nat.cast_le.mpr (Nat.mul_le_mul_right 4 i)).trans
  push_cast
  calc
    _ ≤ (7*(r:ℝ))^2 * 4 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by
        have z : (1:ℝ) ≤ r := by exact_mod_cast hr
        linarith) _) (by norm_num)
    _ = _ := by ring

theorem align_grid (g : 0 < m) (w : 0 < r) (e : x ∈ square (2*(m*r)+1)) :
    ∃ u ∈ square (3*r), x-anchor m u ∈ square m := by
  have p : (0:ℤ) < m := by omega
  have j : (1:ℤ) ≤ r := by omega
  have i : (1:ℤ) ≤ m*r := by nlinarith
  have b (t : ℤ) (h : -(2*((m:ℤ)*r)+1) ≤ t ∧ t ≤ 2*((m:ℤ)*r)+1) :
      -(3*(r:ℤ)) ≤ t / m ∧ t / m ≤ 3*(r:ℤ) := by
    constructor
    · exact (Int.le_ediv_iff_mul_le p).mpr (by nlinarith)
    exact (Int.ediv_lt_iff_lt_mul p (a := t) (b := 3*(r:ℤ)+1)).mpr (by nlinarith) |>
      fun g => by omega
  have a (t : ℤ) : 0 ≤ t-(t/m)*m ∧ t-(t/m)*m < m := by
    rw [mul_comm,show t-m*(t/m) = t%m by have := Int.emod_add_mul_ediv t m;omega]
    exact ⟨Int.emod_nonneg _ p.ne',Int.emod_lt_of_pos _ p⟩
  simp [square] at e
  refine ⟨(x.1/m,x.2/m),?_,?_⟩
  · simpa [square] using And.intro (b x.1 (by omega)) (b x.2 (by omega))
  have x₁ := a x.1
  have x₂ := a x.2
  simp [anchor,square]
  omega

def staffed (s : ℝ) (m r j : ℕ) (t Z : ℝ) :=
  {ω | ∀ w ∈ placements m r, ample s t Z (room w m) j (first m w) (last m w) ω}

theorem staff_bound {C₀ : ℝ} (hs : 0 < s) (ht : 2 ≤ t) (ha : 0 ≤ α) (hz : 0 < Z)
    (hn : (j:ℝ) ≤ C₀*t) (hlarge : 16*C₀ ≤ α*exp (-2*C₀)*Z)
    (eq : Z*t = (m:ℝ)^2) (hr : 0 < r)
    (h : ∀ x y, Windows m x y → α/Z ≤ (law s).real (connection s (arena m) j x y)) :
    (law s).real (staffed s m r j t (α * exp (-2*C₀)*Z))ᶜ ≤
      196 * r^2 * exp (-(α * exp (-2*C₀)*Z)/64) := by
  refine (Marks.Arms.simultaneous hs ht ha hz hn hlarge (placements m r)
    (fun w => room w m) (first m) (last m) ?_ (fun w _ => place_lower hs h w)).trans
      (mul_le_mul_of_nonneg_right (placement_bound m hr) (exp_pos _).le)
  intro w _
  rw [first,last,window_card,window_card,eq,← sq]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _) _


end Sprint
end Tube
end Account
end Room
end Trace
end Toth
