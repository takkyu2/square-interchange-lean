module

public import Toth.ChannelFamily
public import Toth.Keyring

/-! Recover all possible preimages of a sequence of transpositions by reading only two local names at each specified room. -/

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

namespace Renewal
namespace Layout

open Budgeting Billing

variable {k i j l m r : ℕ} {s : ℝ} {u v w a b : ℤ} {D A B : Finset Site}
  {x y z p q : Site} {C : Set Site} {ω ξ : Sample}

variable {L : Lattice k D} {σ τ : Site → Fin (k+1)}

open Real
variable {e : Edge} {a₀ a₁ : Fin (k+1)}

variable {h : ℕ} {t : ℝ} {F J : Finset Edge}
open Pace

variable {W H Y G Z : Group} {X : Set Sample} {d : ℕ} {a' : ℝ} {I : Type*} {f : Site → I}


variable {g : Garden.Gauge} {U V I₀ B₀ : Finset Site} {R N : ℕ}

open Garden


variable {R T R' T' F₀ : Log} {a b c a₃ b₃ : Point}
  {n : ℕ} {t₀ : List Site} {l₀ : List (Point × Point)}
  {K : ℝ≥0∞} {ρ : Log → ℝ≥0∞} {mask : Finset Point → Point → Bool}
  {lab : Site → Site}

def previous (c : Site → Site) (m : ℕ) (x : Site) (T : Log) : Finset Log :=
  let Y := Account.classOf c (keys T) x
  if Y.card ≤ m then (Y ×ˢ Y).image (fun a => turn a.1 a.2 T) else ∅

def ancestors (c : Site → Site) (m : ℕ) : List Site → Log → Finset Log
  | [],T => {T}
  | x::l,T => (ancestors c m l T).biUnion (previous c m x)

theorem previous_size (c : Site → Site) (m : ℕ) (x : Site) (T : Log) :
    (previous c m x T).card ≤ m^2 := by
  unfold previous
  dsimp
  split
  next h =>
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,sq]
    exact Nat.mul_le_mul h h
  simp

theorem ancestor_size (c : Site → Site) (m : ℕ) (l : List Site) (T : Log) :
    (ancestors c m l T).card ≤ (m^2)^l.length := by
  induction l with
  | nil => simp [ancestors]
  | cons x l ih =>
    rw [ancestors,List.length_cons,pow_succ]
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun _ _ => previous_size ..)).trans ?_)
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ih

theorem turn_twice (a b : Point) (R : Log) : turn a b (turn a b R) = R := by
  ext ⟨p,q⟩
  rw [turn_mem,turn_mem,Equiv.swap_apply_self]

theorem class_mem (f : Site → I) (G : Finset Point) (p : Point) (i : I) :
    p ∈ Account.classOf f G i ↔ p ∈ G ∧ unit f p = i := Finset.mem_filter

theorem previous_turn (t : a ∈ keys R) (v : b ∈ keys R) (h : unit lab a = unit lab b)
    (l : (Account.classOf lab (keys R) (unit lab a)).card ≤ m) :
    R ∈ previous lab m (unit lab a) (turn a b R) := by
  unfold previous
  rw [keys_turn t v]
  dsimp only
  rw [ite_eq_left l]
  exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨(class_mem ..).mpr ⟨t,rfl⟩,
    (class_mem ..).mpr ⟨v,h.symm⟩⟩,turn_twice ..⟩

def Untouched (c : Site → Site) (U : Finset Site) (R T : Log) :=
  ∀ a : Point, unit c a ∉ U → ∀ b, (a,b) ∈ T ↔ (a,b) ∈ R

theorem Untouched.go (t : Untouched lab U R T) (a : Untouched lab U T T') : Untouched lab U R T' :=
  fun _ h _ => (a _ h _).trans (t _ h _)

theorem Untouched.map (t : Untouched lab U R T) (h : unit lab a ∉ U)
    (D : Finset Site) (C : Set Site) : mapOf D C T a = mapOf D C R a := by
  have e : (fun q => (a,q) ∈ T) = fun q => (a,q) ∈ R := funext fun b => propext (t a h b)
  exact congrArg (toNext D C) (congrArg (fun P : Point → Prop =>
    if h : ∃ q, P q then h.choose else a) e)

theorem turn_out (u : unit lab a ∈ U) (v : unit lab a = unit lab b) :
    Untouched lab U R (turn a b R) := by
  intro p h q
  have j : p ≠ a := fun t => h (t.symm ▸ u)
  have k : p ≠ b := fun t => h (by rwa [t,← v])
  rw [turn_mem,Equiv.swap_apply_of_ne_of_ne j k]

theorem locate_dest (h : Realized s D C lab R) (t : b ∈ keys R) :
    ∃ a, a ∈ keys R ∧ unit lab a = unit lab b ∧ (a,mirror b) ∈ R := by
  obtain ⟨ω,rfl⟩ := h
  obtain ⟨a,g,u⟩ := dest_onto (source_mem.mp t)
  have k : unit lab a = unit lab b := (in_zone.mp g.inside).2
  have v : (a,mirror b) ∈ data s D C lab ω :=
    data_mem.mpr (by unfold feed zone;rw [k];exact ⟨g,u⟩)
  exact ⟨_,keys_mem.mpr ⟨_,v⟩,k,v⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
