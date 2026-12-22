module

public import Toth.Rescue
public import Toth.Stages

/-! Charge the ordinary switches of an interrupted route in sequence, permitting a different support at each stage. -/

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

open Ear
variable {v : I → Bool} {J : Finset Edge} {G : ℕ → Set Sample} {i n : ℕ}
  {L : List (Job Point)} {g : Point → Point ⊕ Point}

def Longer (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (J : Finset Edge) (v : I → Bool) (G : ℕ → Set Sample) (K : ℝ≥0∞) (n : ℕ) :=
  (∀ i, MeasurableSet (G i)) ∧ ∀ i < n, ∀ p : Point, p.1 ∈ D → v (unit c p) = true →
    Boundaries s (zone D c p) C J (G i) (G (i+1)) K

def Accepted (c : Site → I) (v : I → Bool) (R : Log) (L : List (Job Point)) :=
  ∀ x, SiteOf L x → x ∈ keys R ∧ v (unit c x) = true

theorem entry_accepted (k : Target.OnKeys s ξ D C c v L) : Accepted c v (data s D C c ξ) L :=
  fun _ a => ⟨source_mem.mpr (k _ a).1,(k _ a).2⟩

theorem Longer.series (b : Longer s D C c J v G K n) (a : Available s J ω)
    (y : Accepted c v R L) (m : i+L.length ≤ n)
    (u : portionOf s D C c J ω (G i) R ≠ 0)
    (t : SeriesOf (unit c) L (mapOf D C R) g) :
    ∃ T, portionOf s D C c J ω (G (i+L.length)) T ≠ 0 ∧
      keys T = keys R ∧ mapOf D C T = g ∧
      portionOf s D C c J ω (G i) R ≤ K^L.length * portionOf s D C c J ω (G (i+L.length)) T := by
  induction L generalizing i R with
  | nil =>
    cases t
    exact ⟨R,u,rfl,rfl,by simp⟩
  | cons j L ih =>
    obtain ⟨x,cx⟩ := y _ ⟨j,.head _,.inl rfl⟩
    obtain ⟨z,_⟩ := y _ ⟨j,.head _,.inr rfl⟩
    have h := realized_part u
    rw [List.length_cons] at m ⊢
    cases t with
    | @next _ _ _ _ g' k t' =>
      have q := (b.2 i (by omega) _ (h.use x) cx).pay (b.1 _) a x z k.same
      have e := h.swaps x z k.distinct k.same
      have r : mapOf D C (turn j.start j.last R) = g' := by
        funext l
        by_cases tx : l = j.start
        · subst l; exact e.left.trans k.left.symm
        by_cases ty : l = j.last
        · subst l; exact e.right.trans k.right.symm
        exact (e.other _ tx ty).trans (k.other _ tx ty).symm
      have a₁ : portionOf s D C c J ω (G (i+1)) (turn j.start j.last R) ≠ 0 :=
        fun d => u (nonpos_iff_eq_zero.mp (by simpa [d] using q))
      have a₂ : Accepted c v (turn j.start j.last R) L := by
        rintro l ⟨w,a,e⟩
        rw [keys_turn x z]
        exact y _ ⟨w,.tail _ a,e⟩
      obtain ⟨T,p,w,e,k⟩ := ih a₂ (by omega) a₁ (r.symm ▸ t')
      rw [show i + (L.length+1) = i+1 + L.length by omega,pow_succ']
      refine ⟨_,p,w.trans (keys_turn x z),e,?_⟩
      rw [mul_assoc]
      exact q.trans (mul_le_mul_of_nonneg_left k bot_le)

theorem unselected {f : Point → Point ⊕ Point} (k : SeriesOf (unit c) L f g)
    (m : ¬SiteOf L x) : g x = f x := by
  induction k with
  | nil => rfl
  | @next j L f g h s _ ih =>
    exact (ih (by rintro ⟨i,u,b⟩;exact m ⟨_,.tail _ u,b⟩)).trans
      (s.other _ (fun e => m ⟨j,.head _,.inl e⟩) (fun e => m ⟨j,.head _,.inr e⟩))

variable {O : Type*} {keep : Point → Bool} {ok : Point → Prop} {index : Point → O}
  {V : Finset (Point ⊕ Point)} {code : V → Option O} {a b : Point}

structure Guided (D A : Finset Site) (C : Set Site) (c : Site → I) (keep : Point → Bool)
    (a b : Point) (ok : Point → Prop) (index : Point → O)
    {V : Finset (Point ⊕ Point)} (code : V → Option O) (R T : Log) : Prop where
  domains : keys T = keys R
  inside : ∀ x, Target.affected A c x → mapOf D C T x = mapOf D C R x
  encoded : ∃ f, Coded (unit c) keep (Target.affected A c) (.inl a) (.inl b)
    ok index code f (mapOf D C T) ∧
    ∀ x, ¬Target.affected A c x → mapOf D C R x = f x

theorem Guided.unique {R' : Log}
    (r : Realized s D C c R) (r' : Realized s D C c R')
    (i : Guided D A C c keep a b ok index code R T)
    (j : Guided D A C c keep a b ok index code R' T) : R = R' := by
  refine recover_log r r' (i.domains.symm.trans j.domains) ?_
  funext x
  by_cases k : Target.affected A c x
  · exact (i.inside _ k).symm.trans (j.inside _ k)
  obtain ⟨_,t₁,c₁⟩ := i.encoded
  obtain ⟨_,t₂,c₂⟩ := j.encoded
  exact (c₁ _ k).trans ((t₁.recovers t₂ _ k).trans (c₂ _ k).symm)

theorem Longer.pay (h : Longer s D C c J v G K n) (f : Available s J ω)
    (k : 1 ≤ K) (empty : Invisible (unit c) v (Target.affected A c))
    (u : portionOf s D C c J ω (G 0) R ≠ 0)
    (m : L.length ≤ n) (a₀ : Accepted c v R L)
    (t : SeriesOf (unit c) L (mapOf D C R) g)
    {z : Point → Point ⊕ Point} (d : Coded (unit c) keep (Target.affected A c)
      (.inl a) (.inl b) ok index code z g)
    (x₀ : ∀ x, ¬Target.affected A c x → mapOf D C R x = z x) :
    ∃ T, Guided D A C c keep a b ok index code R T ∧ mapOf D C T = g ∧
      portionOf s D C c J ω (G 0) R ≤ K^n * phase s D C c J ω T := by
  obtain ⟨T,_,l,e,b⟩ := h.series f a₀ (by simpa using m : 0+L.length ≤ n) u t
  refine ⟨_,⟨l,?_,z,by rwa [e],x₀⟩,e,b.trans (mul_le_mul'
    (pow_le_pow_right₀ k m) (section_le ..))⟩
  intro p hp
  rw [e]
  exact unselected t fun i => Bool.false_ne_true ((empty _ hp).symm.trans (a₀ p i).2)


end Account
end Room
end Trace
end Toth
