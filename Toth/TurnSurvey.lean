module

public import Toth.GuardedSwitch
public import Toth.WindowPrice
public import Toth.Turns

/-! The entrance pair test for ordered lanes and recovery of the two original destinations. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {H : Set Site} {v : I → Bool} {V : Finset Point → I → Bool}
  {J : Finset Edge} {U : Set Sample} {e : List Point}

open Ear Seal

open Renewal Renewal.Layout Renewal.KeyEdit
variable {k a N M : ℕ} {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}

namespace Course

variable {S T U₀ W : Set Site} {I₀ J₀ : List (Set Site)} {m i h : ℕ} {δ : ℝ}

def courses (s : ℝ) (D : Finset Site) (A B C E : Set Site) (I J : List (Set Site)) : Event :=
  Tally.pair (census s D A B I) (census s D C E J)

def extended (s : ℝ) (D : Finset Site) (A B C E : Set Site) (I : List (Set Site)) : Event :=
  Tally.pair (census s D A E I) (stream s D C B)

theorem courses_known (s : ℝ) (D : Finset Site) (A B C E : Set Site) (I J : List (Set Site)) :
    Known (courses s D A B C E I J) :=
  fun z => ((observed s D A B I).visible z.1).inter ((observed s D C E J).visible z.2)

theorem extended_known (s : ℝ) (D : Finset Site) (A B C E : Set Site) (I : List (Set Site)) :
    Known (extended s D A B C E I) :=
  fun z => ((observed s D A E I).visible z.1).inter ((regular s D C B).visible z.2)

def bothFit (D : Finset Site) (c : Site → Site) (A B C E : Set Site) (I J : List (Set Site)) :
    PairTest := fun H z P Q => terminals A B C E H z P Q ∧
      Fits (reads D c) I P.letters ∧ Fits (reads D c) J Q.letters

theorem bothFit_inv (D : Finset Site) (c : Site → Site) (A B C E : Set Site)
    (I J : List (Set Site)) : Invariant (bothFit D c A B C E I J) := by
  rintro H z P Q ⟨t,p,q⟩ u κ
  exact ⟨terminals_inv A B C E H z P Q t u κ,fits_map.mpr p,fits_map.mpr q⟩

theorem courses_sub (g : Garden.Gauge)
    (e : Respects D (owner L σ) (S::I₀) (U₀::J₀)) (j : Respects D (owner L σ) [T] [W]) :
    ∀ z, courses s D A B C E (S::I₀) [T] z ⊆ Layout.recorded L σ g s ∅ id
      (bothFit D (owner L σ) A B C E (U₀::J₀) [W]) z := by
  rintro z ω ⟨a,b⟩
  obtain ⟨_,u,w₁,w₂,w₃⟩ := enter_course a e
  obtain ⟨_,v,t₁,t₂,t₃⟩ := enter_course b j
  exact ⟨_,_,u,v,⟨w₁,w₂,t₁,t₂⟩,w₃,t₃⟩

theorem fit_kept (s : ℝ) (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (h : Disjoint A C) : ReturnTest L σ g s ∅ (bothFit D (owner L σ) A B C E I₀ J₀)
      false (streamPair s D A B C E) := by
  rintro ⟨p,q⟩ ω P Q i j ⟨⟨a,b,c,d⟩,_⟩
  refine ⟨?_,fun ξ P' Q' y z v w => ?_⟩
  · change (mirror p).1 ∈ A at a
    change (mirror q).1 ∈ C at c
    exact fun e => Set.disjoint_left.mp h (show (mirror q).1 ∈ A from
      by rw [← show p = q from e];exact a) c
  change P'.terminal = P.terminal at v
  change Q'.terminal = Q.terminal at w
  exact ⟨member.mpr (arrive y a (v.symm ▸ b)),member.mpr (arrive z c (w.symm ▸ d))⟩

def future (L : Lattice k D) (J : List (Set Site)) : Set Site :=
  {x | ∀ S ∈ J, L.anchor x ∉ S}

def ApartFrom (U W : Set Site) (J : List (Set Site)) (n : ℕ) :=
  ∀ x ∈ U, x ∈ W → ∀ S ∈ J, ∀ y ∈ S, n < span x y

theorem prior_hidden (t : Starts s ω D ∅ (owner L σ) p P)
    (J : List (Set Site)) (H : Finset Site) :
    Hidden (reads D (owner L σ)) (Layout.visible (owner L σ) (Layout.screen (future L J)) H)
      J P.letters := by
  intro x i S u w
  have j := (wins L σ (t.read x i).mem).label
  apply Bool.eq_false_iff.mpr
  intro r
  have f : unit (owner L σ) x ∈ future L J ∧ unit (owner L σ) x ∉ H := of_decide_eq_true r
  exact f.1 S u (w (seated j))

theorem fit_finds (s : ℝ) (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (f : Forced A B C E U₀ W J₀) (l : ApartFrom U₀ W J₀ n) (r : reachCap k m ≤ n) :
    FindsInside L σ g s ∅ (future L J₀) m (bothFit D (owner L σ) A B C E (U₀::J₀) [W]) := by
  rintro z ω P Q i j ⟨⟨a,b,c,d⟩,u,v⟩ y
  rw [Fits] at v
  obtain ⟨e,t,x,w₁,w₂,w₃,o,p⟩ := common (connected_rooms L σ) f i j a b c d u v
    (prior_hidden i J₀ (hidden L σ g s ω)) y
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp w₃
  have k₀ := (wins L σ (j.read q h).mem).label
  have a₁ := o (seated k₀)
  have a₂ := p (seated k₀)
  have d₁ : Buffered L (future L J₀) m (unit (owner L σ) q) := by
    intro y _ a S j z
    exact (l _ a₁ a₂ _ j _ z).not_ge (a.trans r)
  have d₂ := d₁ _ k₀ (by simp [span,unit])
  refine ⟨_,⟨?_,e,t,w₁,List.mem_map.mpr ⟨q,h,rfl⟩⟩,d₁⟩
  by_contra y
  exact Bool.noConfusion (w₂.symm.trans (decide_eq_true (And.intro d₂ y)))

theorem fit_settles (s : ℝ) (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (h : Disjoint A C) :
    Settles L σ g s ∅ (Layout.visible (owner L σ) (Layout.screen (future L J₀)))
      (bothFit D (owner L σ) A B C E (U₀::J₀) [W]) (extended s D A B C E (W::U₀::J₀)) := by
  rintro z ω P Q i j t
  refine ⟨(fit_kept s L σ g h z ω P Q i j t).1,?_⟩
  obtain ⟨⟨a,b,c,d⟩,u,v⟩ := t
  rw [Fits] at v
  intro F G e ξ y w _ _
  exact ⟨leave_course y a (e.exits.1.symm ▸ d)
    (append_turn u (prior_hidden i J₀ _) v e),member.mpr (arrive w c (e.exits.2.symm ▸ b))⟩

def Widens (I J : List (Set Site)) (n : ℕ) :=
  List.Forall₂ (fun U V => ∀ x ∈ U, ∀ y, span x y ≤ n → y ∈ V) I J

theorem Widens.respects (e : Widens I₀ J₀ n) (L : Lattice k D) (σ : Site → Fin (k+1))
    (j : 56*k ≤ n) : Respects D (owner L σ) I₀ J₀ := by
  refine List.Forall₂.imp (fun U V r x h w y p => r x w y ?_) e
  exact (room_span (area_mem.mpr ⟨h,rfl⟩) (show y ∈ room L σ (owner L σ x) from p)).trans j

theorem turn_costs (v : Layout.Family s g a k N 4) (L : Lattice k D)
    (v₀ : 2*h+1 ≤ i) (u : g.b ≤ 100*i) (d : D ⊆ square (h*2^i))
    (j : Real.exp (-(g.b:ℝ)) ≤ δ)
    (e : Widens (S::I₀) (U₀::J₀) n) (t : Widens [T] [W] n)
    (l : ApartFrom U₀ W J₀ n) (r : reachCap k (100*i) ≤ n) :
    Costs s D A B C E S T U₀ W I₀ J₀ (Real.exp ((a:ℝ)^52)) δ := by
  right
  intro y f
  refine ⟨_,granted_le L g s (100*i),small_grant L v v₀ u d,?_⟩
  have p : 56*k ≤ n := (Nat.le_add_right ..).trans r
  apply grant_pair L g s (100*i) (courses_known s D A B C E (S::I₀) [T])
    (known_pair s D A B C E) (extended_known s D A B C E (W::U₀::J₀))
  intro τ
  let σ := Layout.extend τ
  have b := guarded_cost v le_rfl (empty_cuts _) (bothFit_inv D (owner L σ) A B C E _ _)
    (known_pair s D A B C E) (extended_known s D A B C E _)
    (fit_finds s L σ g f l r) (fit_kept s L σ g y) (fit_settles s L σ g y)
  refine le_trans (weight_le _ ?_) (b.trans (add_le_add
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal j) bot_le) le_rfl))
  exact fun z _ h => ⟨h.1,courses_sub g (e.respects L σ p) (t.respects L σ p) z h.2⟩

open Filter Real

theorem budget_turns (s : ℝ) (hs : 0 < s) (h : ℕ) (j : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i : ℕ in atTop,
      ∀ D : Finset Site, WideBox (2^i/324) D → D ⊆ square (h*2^i) →
      ∀ A B C E S T U W I J, Widens (S::I) (U::J) (2^i) → Widens [T] [W] (2^i) →
        ApartFrom U W J (2^i) → Costs s D A B C E S T U W I J K δ := by
  obtain ⟨a,v,o⟩ := ((family_eventually s hs 4).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/δ)))).exists
  let g := patternGauge a
  let k := a^48
  have j' : exp (-(g.b:ℝ)) ≤ δ := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _),mul_comm,← div_le_iff₀ j]
    have l : (a:ℝ) ≤ g.b := by
      exact Nat.cast_le.mpr (show a ≤ a^84 from Nat.le_self_pow (by decide) _)
    linarith [add_one_le_exp (g.b:ℝ)]
  refine ⟨_,exp_pos ((a:ℝ)^52),?_⟩
  filter_upwards [eventually_ge_atTop (2*h+1),eventually_ge_atTop g.b,
    thin_enough k 1,eventually_ge_atTop (324*k)] with i h₁ h₂ h₃ h₄ D b d
  have z : k ≤ 2^i/324 := by
    rw [Nat.le_div_iff_mul_le (by decide),Nat.mul_comm]
    exact h₄.trans (Nat.lt_two_pow_self.le)
  obtain ⟨x,y,p,q,rfl⟩ := b
  have c : WideBox k (Layout.rectangle x y) := ⟨x,y,by omega,by omega,rfl⟩
  obtain ⟨L⟩ := c.grid (Nat.zero_lt_of_lt (v.basic.nat.trans_le v.a_k))
  rw [one_mul] at h₃
  exact fun _ _ _ _ _ _ _ _ _ _ e t l => turn_costs v L h₁ (h₂.trans (by omega)) d j' e t l h₃

end Course
end Tube
end Account
end Room
end Trace
end Toth
