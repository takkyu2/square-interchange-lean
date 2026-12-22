module

public import Toth.Waiting
public import Toth.Pause

/-! A menu with n copies of the direct move, one copy per auxiliary port, and identity only for early returns. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}

open Selection Quota

variable {X Y : Site} {keep : Point → Bool} {J : Finset Edge} {r : Point}
  {back : Log → Finset Point} {n N : ℕ}

def proposed {n : ℕ} : Fin n ⊕ Point → Ticket := Sum.elim (fun _ => none) some

def screen (back : Log → Finset Point) (N : ℕ) (T : Log) :=
  if (back T).card ≤ N then back T else ∅

def options (s : ℝ) (D : Finset Site) (c : Site → I) (keep : Point → Bool)
    (X Y : Site) (back : Log → Finset Point) (n N : ℕ) :
    Menu Log (Fin n ⊕ Point) n (n+N) where
  link R a := Connect s D {X,Y} c keep X Y R (proposed a)
  entry R := Finset.univ.disjSum (keys R)
  exit T := Finset.univ.disjSum (screen back N T)
  num T := by simp [screen];split <;> simp_all
  uniq a b := Connect.unique a b
  back a b := Connect.recover a b

def service (s : ℝ) (D : Finset Site) (c : Site → I) (keep : Point → Bool)
    (X Y : Site) (back : Log → Finset Point) (n N : ℕ) :=
  (options s D c keep X Y back n N).pause (Waiting D X Y)

def Supply (s : ℝ) (D : Finset Site) (c : Site → I) (keep : Point → Bool)
    (X Y : Site) (back : Log → Finset Point) (n N : ℕ) (R : Log) : Prop :=
  (∃ g, Move D c keep X Y none R (mapOf D {X,Y} R) g) ∨
  ∃ F : Finset Point, n ≤ F.card ∧ ∀ a ∈ F, ∃ g,
    Move D c keep X Y (some a) R (mapOf D {X,Y} R) g ∧
    ∀ T, Connect s D {X,Y} c keep X Y R (some a) T → mapOf D {X,Y} T = g →
      a ∈ back T ∧ (back T).card ≤ N

theorem Supply.ready (h : Supply s D c keep X Y back n N R) (k : 1 ≤ K)
    (v : Covered s D {X,Y} c J ω keep K) (z : phase s D {X,Y} c J ω R ≠ 0) :
    (options s D c keep X Y back n N).Ready R := by
  let V := options s D c keep X Y back n N
  rcases h with ⟨g,m⟩|⟨F,b,t⟩
  · obtain ⟨T,r,_⟩ := v.realize k z m
    let A := (Finset.univ : Finset (Fin n)).image (@Sum.inl (Fin n) Point)
    have e : A ⊆ V.choices R := by
      intro a ha
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨by simp [V,options],T,r,by simp [V,options]⟩
    simpa [Menu.Ready,A,Finset.card_image_of_injective _ Sum.inl_injective,V] using
      Finset.card_le_card e
  have e : F.image (@Sum.inr (Fin n) Point) ⊆ V.choices R := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨g,m,l⟩ := t u hu
    obtain ⟨T,r,b,_⟩ := v.realize k z m
    obtain ⟨k,j⟩ := l T r b
    have hu' : u ∈ keys R := m.2.2.1
    exact Finset.mem_filter.mpr ⟨by simp [V,options,hu'],T,r,by simp [V,options,screen,j,k]⟩
  exact b.trans (by simpa [Finset.card_image_of_injective _ Sum.inr_injective,V] using
    Finset.card_le_card e)

theorem service_full (hn : 0 < n) (k : 1 ≤ K)
    (h : ¬ Waiting D X Y R → Covered s D {X,Y} c J ω keep K ∧
      Supply s D c keep X Y back n N R) :
    let V := service s D c keep X Y back n N
    (∑' T, V.tab (phase s D {X,Y} c J ω) (K^6) R T) = phase s D {X,Y} c J ω R := by
  intro V
  by_cases z : phase s D {X,Y} c J ω R = 0
  · exact le_antisymm (V.cap _ _ _ hn) (z ▸ bot_le)
  apply Menu.pause_filled hn (one_le_pow₀ k)
  intro t
  obtain ⟨cost,u⟩ := h t
  refine ⟨u.ready k cost z,?_⟩
  intro a _ T e _
  obtain ⟨U,w,_,b⟩ := cost.realize k z
    (show Connect s D {X,Y} c keep X Y R (proposed a) T from e).way
  exact (w.unique e) ▸ b

end Account
end Room
end Trace
end Toth
