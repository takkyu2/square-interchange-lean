module

public import Toth.Backwards

/-! Install one command at a time. Already satisfied requests survive, including when the new command was already present. -/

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

def RetainsCommands (F R T : Log) :=
  ∀ a b, (a,b) ∈ F → (a,mirror b) ∈ R → (a,mirror b) ∈ T

theorem Program.kept (h : Program L σ U s ω C F₀ n)
    (u : (a,b) ∈ F₀) (r : Realized s D C (owner L σ) R)
    (t : (c,mirror b) ∈ R) : RetainsCommands F₀ R (turn a c R) := by
  intro x y v w
  rw [turn_mem]
  by_cases p : x = a
  · have e := h.left v u p
    cases e
    rw [Equiv.swap_apply_left]
    exact t
  have q : x ≠ c := by
    intro l
    subst x
    have e := flip_inj (r.single w t)
    exact p (congrArg Prod.fst (h.right v u e))
  rwa [Equiv.swap_apply_of_ne_of_ne p q]

def CanUse (c : Site → Site) (U : Finset Site) (m : ℕ) (mask : Finset Point → Point → Bool)
    (E : Finset Point) :=
  ∀ a ∈ E, unit c a ∈ U → mask E a = true ∧ (Account.classOf c E (unit c a)).card ≤ m

structure Stamp (lab : Site → Site) (U : Finset Site) (m : ℕ) (F₀ R T : Log)
    (a b : Point) : Prop where
  back : R ∈ previous lab m (unit lab a) T
  stable : Untouched lab U R T
  domains : keys T = keys R
  kept : RetainsCommands F₀ R T
  added : (a,mirror b) ∈ T

theorem priced_positive {a b k : ℝ≥0∞} (h : a ≠ 0) (r : a ≤ k*b) : b ≠ 0 := by
  intro e
  rw [e,mul_zero] at r
  exact h (le_bot_iff.mp r)

theorem Program.one (h : Program L σ U s ω C F₀ n)
    (w : Prices s D C (owner L σ) mask ρ K) (p : ρ R ≠ 0)
    (i : CanUse (owner L σ) U m mask (keys R))
    (e : keys R = keys (data s D C (owner L σ) ω))
    (u : (a,b) ∈ F₀) :
    ∃ T, ρ T ≠ 0 ∧ ρ R ≤ K * ρ T ∧ Stamp (owner L σ) U m F₀ R T a b := by
  have v : Command L σ U s ω C a b := h.valid _ u
  have x : a ∈ keys R := e.symm ▸ source_mem.mpr v.first
  have y : b ∈ keys R := e.symm ▸ source_mem.mpr v.last
  have d := w.start _ p
  obtain ⟨c,g,l,t⟩ := locate_dest d y
  have q := v.same.trans l.symm
  have j := i _ x v.label
  have o := w.cost R _ _ x g q j.1
  refine ⟨_,priced_positive p o,o,previous_turn x g q j.2,turn_out v.label q,
    keys_turn x g,h.kept u d t,?_⟩
  rwa [turn_mem,Equiv.swap_apply_left]

structure Performed (lab : Site → Site) (U : Finset Site) (m : ℕ) (F₀ R T : Log)
    (l : List (Point × Point)) : Prop where
  back : R ∈ ancestors lab m (l.map (fun v => unit lab v.1)) T
  stable : Untouched lab U R T
  domains : keys T = keys R
  kept : RetainsCommands F₀ R T
  done : ∀ a b, (a,b) ∈ l → (a,mirror b) ∈ T

theorem Program.run (h : Program L σ U s ω C F₀ n)
    (w : Prices s D C (owner L σ) mask ρ K) (p : ρ R ≠ 0)
    (i : CanUse (owner L σ) U m mask (keys R))
    (e : keys R = keys (data s D C (owner L σ) ω))
    (u : ∀ z ∈ l₀, z ∈ F₀) :
    ∃ T, ρ T ≠ 0 ∧ ρ R ≤ K^l₀.length * ρ T ∧ Performed (owner L σ) U m F₀ R T l₀ := by
  induction l₀ generalizing R with
  | nil =>
    exact ⟨_,p,by simp,by simp [ancestors],fun _ _ _ => Iff.rfl,rfl,fun _ _ _ v => v,by simp⟩
  | cons x l ih =>
    obtain ⟨a,b⟩ := x
    have v := u (a,b) (.head l)
    obtain ⟨Q,y,z,t⟩ := h.one w p i e v
    obtain ⟨T,o,k,c⟩ := ih y (by rw [t.domains];exact i)
      (t.domains.trans e) (fun _ g => u _ (.tail _ g))
    refine ⟨T,o,?_,?_,t.stable.go c.stable,c.domains.trans t.domains,
      fun _ _ j e => c.kept _ _ j (t.kept _ _ j e),?_⟩
    · rw [List.length_cons,pow_succ',mul_assoc]
      exact z.trans (mul_le_mul_of_nonneg_left k bot_le)
    · rw [List.map_cons,ancestors]
      exact Finset.mem_biUnion.mpr ⟨_,c.back,t.back⟩
    intro x y g
    rcases List.mem_cons.mp g with j|j
    · cases j; exact c.kept _ _ v t.added
    exact c.done _ _ j

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
