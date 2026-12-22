module

public import Toth.ParentCodes
public import Toth.InnerExits

/-! Reinterpret simultaneous routes in opened rooms and unchanged exterior entries as a switch of the prescribed terminals. -/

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

variable {u₁ : PanelRead L σ s} {X₁ Y₁ Z₁ : Set Sample}


variable {P₀ : ℕ} {E : Finset Edge} {ζ η : Sample}

variable {α : Type} [Fintype α] {x₀ y₀ : α → Point} {S : Finset Site} {N₀ : Nodes α U}


open Ear KeyEdit Planar

variable {P Q P' Q' : Route} {v₀ : Site → Bool} {sw : Bool}
  {l₁ l₂ l₃ l₄ l₅ l₆ : List Point} {jobs : List (Job Point)}
  {keep : Point → Bool} {O : Type} {ok : Point → Prop} {idx : Point → O}
  {V₀ : Finset (Point ⊕ Point)} {r₀ r₁ : Point → Point ⊕ Point}

variable {H₀ : Point → Prop} {r₂ : Point → Point ⊕ Point}

variable {S : Finset Site} {V₁ : Finset Site → Site → Bool} {V₂ : Finset Site → Point → Bool}
  {ζ η : Sample} {y₁ y₂ : Point}

theorem affected_source {I : Type*} {f : Site → I} (h : Target.affected A f a) :
    ∃ x ∈ A, f x = unit f a := Finset.mem_image.mp h

theorem affected_le (h : Target.affected (precinct L σ U) (owner L σ) a) :
    unit (owner L σ) a ∈ U := by
  obtain ⟨x,i,t⟩ := affected_source h
  exact t ▸ (precinct_mem.mp i).2

theorem affected_iff (h : U ⊆ L.labels) :
    Target.affected (precinct L σ U) (owner L σ) a ↔ unit (owner L σ) a ∈ U := by
  refine ⟨affected_le,fun l => ?_⟩
  have u := seated (σ := σ) (h l)
  exact Target.closed _ _ (base _) a (area_mem.mp u).2 (Target.inside (precinct_room l u) _)

theorem Untouched.key (t : Untouched lab U R T) (h : unit lab a ∉ U) :
    a ∈ keys T ↔ a ∈ keys R := by simp only [keys_mem,t _ h]

theorem paths_pair (i : Starts s ω D C (owner L σ) a P)
    (j : Starts s ω D C (owner L σ) b Q)
    (p : Trim (Target.affected (precinct L σ U) (owner L σ)) P l₁ y₁ l₃)
    (q : Trim (Target.affected (precinct L σ U) (owner L σ)) Q l₂ y₂ l₄)
    (m : Delivers L σ U C (Target.two y₁ y₂)
      (Target.reverseAt sw (Ear.tip P l₃) (Ear.tip Q l₄)) (fun _ => unit (owner L σ) y₁) R) :
    pair (unit (owner L σ)) (Target.affected (precinct L σ U) (owner L σ))
      (mapOf D C R) y₁ y₂ (Ear.tip P l₃) (Ear.tip Q l₄) sw := by
  have f := m false
  have w := m true
  have r₁ := (Target.trim_exit whole_precinct i p).2
  have r₂ := (Target.trim_exit whole_precinct j q).2
  cases sw <;> simp [Target.reverseAt,Target.two,r₁,r₂] at f w
  · obtain ⟨_,t,_⟩ := f
    exact ⟨⟨_,t⟩,w⟩
  obtain ⟨_,t,_⟩ := f
  exact ⟨⟨_,t⟩,w⟩

theorem series_pay (w : Prices s D C lab mask ρ K) (p : ρ R ≠ 0)
    (z : ∀ a, SiteOf jobs a → a ∈ keys R ∧ mask (keys R) a = true)
    (t : SeriesOf (unit lab) jobs (mapOf D C R) r₁) :
    ∃ T, ρ T ≠ 0 ∧ keys T = keys R ∧ mapOf D C T = r₁ ∧ ρ R ≤ K^jobs.length * ρ T := by
  induction jobs generalizing R with
  | nil =>
    cases t
    exact ⟨R,p,rfl,rfl,by simp⟩
  | cons j J ih =>
    obtain ⟨x,cx⟩ := z _ ⟨j,.head _,.inl rfl⟩
    obtain ⟨y,_⟩ := z _ ⟨j,.head _,.inr rfl⟩
    cases t with
    | @next _ _ _ _ g' k t' =>
      have q := w.cost R _ _ x y k.same cx
      have e := (w.start _ p).swaps x y k.distinct k.same
      have r : mapOf D C (turn j.start j.last R) = g' := by
        funext l
        by_cases tx : l = j.start
        · subst l;exact e.left.trans k.left.symm
        by_cases ty : l = j.last
        · subst l;exact e.right.trans k.right.symm
        exact (e.other _ tx ty).trans (k.other _ tx ty).symm
      obtain ⟨T,u,b,d,h⟩ := ih (priced_positive p q) (by
        rintro l ⟨j',a,b⟩
        rw [keys_turn x y]
        exact z _ ⟨j',.tail _ a,b⟩) (r.symm ▸ t')
      refine ⟨_,u,b.trans (keys_turn x y),d,?_⟩
      rw [List.length_cons,pow_succ',mul_assoc]
      exact q.trans (mul_le_mul_of_nonneg_left h bot_le)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
