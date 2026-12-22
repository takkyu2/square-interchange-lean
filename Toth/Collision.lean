module

public import Toth.Inverse

/-! An inaccessible common cell is required only inside the annular strip. Its position need not be fixed in advance. -/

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

namespace Seal

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}


open Planar

variable {P Q F G : Route} {m n r b N l h : ℕ} {u : Point}
  {v : Finset Point → Point → Bool} {U : Set Sample} {J : Finset Edge}

open Ear

def maskOf (c : Site → I) (v : Finset Point → I → Bool) (E : Finset Point) :=
  lit (unit c) (v E)

def Collision (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (v : Finset Point → I → Bool) (p q : Point) (U : Set Sample) (r b : ℕ)
    (spec : Point → Point → Prop) :=
  {ω ∈ U |
    let V := v (keys (data s D C c ω))
    let k := lit (unit c) V
    ∃ (P Q : Route) (e : List Point), Starts s ω D C c p P ∧ Starts s ω D C c q Q ∧
      spec P.terminal Q.terminal ∧
      Thin (unit c) V P.letters e ∧
      ¬ Contact (unit c) (P.letters.filter k) (Q.letters.filter k) ∧
      ∃ i ∈ e.map (unit c), V i = false ∧ i ∈ Q.letters.map (unit c) ∧
        ∃ z ∈ region D c i, z ∈ square b ∧ z ∉ square r}

variable {V : Finset Point → I → Bool} {a : ℕ}

theorem first_collision (net : Network (region D c)) (t : D ⊆ square (n-1))
    (i : square m ⊆ D) :
    firstFail s D c U (maskOf c V) r m b n N u ⊆
      Collision s D cut c V origin u U r m (fun _ _ => ¬timeZero u) := by
  rintro ω ⟨l,y,_,⟨e,G,g,h,w⟩,P,Q,p,q,k⟩
  obtain rfl := q.unique g
  obtain ⟨a,z⟩ := thin (unit c) (V (keys (data s D cut c ω))) P.letters
  have j : origin.1 ∈ square r := by simp [origin,base,square_iff]
  exact ⟨y,_,_,_,p,q,e,z,k,
    z.counted p.thread w.center net (area_partition D c) j (fun e => leaving p t l (i e)) k⟩

theorem boundary_far (t : square (b+1) ⊆ D) (i : Room.port s ω D C p) (a : ¬timeZero p) :
    p.1 ∉ square b := by
  intro y
  rcases i with h|⟨k,z,_,_,d,rfl⟩
  · exact a h.2.2
  have w : span (src D z.1) (dst D z.1) ≤ 1 := by
    unfold src dst
    split <;> simp [span,tip] <;> cases z.1.2 <;> decide
  apply d.1
  apply t
  change dst D z.1 ∈ square b at y
  rw [square_iff] at y ⊢
  unfold span at w
  omega

theorem next_collision (net : Network (region D c)) (t : square (b+1) ⊆ D) :
    nextFail s D c U (maskOf c V) r b N u ⊆
      Collision s D cut c V u origin U r b (fun p _ => ¬timeZero u ∧ p = origin) := by
  rintro ω ⟨⟨L,l,_,w⟩,y,_,⟨e,G,g,h⟩,P,Q,p,q,k⟩
  obtain rfl := p.unique g
  obtain rfl := q.unique l
  let v := V (keys (data s D cut c ω))
  obtain ⟨a,z⟩ := thin (unit c) v P.letters
  refine ⟨y,P,Q,a,p,q,⟨e,h⟩,z,k,?_⟩
  have j : P.terminal.1 ∈ square r := by simp [h,origin,base,square_iff]
  have f := boundary_far t p.1 e
  let H := insert P.terminal.1 (insert u.1 (touched (unit c) (region D c) a))
  have l := (z.thread p.thread).walk net (V := H) (empty_subset _)
    (fun _ m => .inr (.inr m)) (.inr (.inl rfl)) (.inl rfl)
  obtain ⟨z',⟨⟨⟨i,m,g⟩,l'⟩,o⟩,k'⟩ := w.blocks j f l.flip
  rcases k' with rfl|rfl|⟨i',d,a⟩
  · contradiction
  · contradiction
  obtain rfl := area_partition D c _ _ _ g a
  exact ⟨_,d,Bool.eq_false_iff.mpr fun t => k (z.compare.mpr ⟨_,d,t,m⟩),m,z',g,l',o⟩


theorem restrict {p q : Point} {X Y : Set Sample}
    {want : Finset Point → (Point → Point ⊕ Point) → Prop}
    (t : Repairs s D C c p q want K Y) (u : X ⊆ Y) :
    Repairs s D C c p q want K X := by
  obtain ⟨Z,w,l,h,e⟩ := t
  exact ⟨Z,w,u.trans l,h,e⟩

def InnerCover (s : ℝ) (D : Finset Site) (c : Site → I) (V : Finset Point → I → Bool)
    (U : Set Sample) (r m b : ℕ) (K : ℝ≥0∞) :=
  ∀ u, Repairs s D cut c origin u (seen D c b u) K
    (Collision s D cut c V origin u U r m (fun _ _ => ¬timeZero u))

def OuterCover (s : ℝ) (D : Finset Site) (c : Site → I) (V : Finset Point → I → Bool)
    (U : Set Sample) (r b : ℕ) (K : ℝ≥0∞) :=
  ∀ u, Repairs s D cut c u origin (back D u) K
    (Collision s D cut c V u origin U r b (fun p _ => ¬timeZero u ∧ p = origin))

theorem InnerCover.bound (h : InnerCover s D c V U r m b K)
    (net : Network (region D c)) (t : D ⊆ square (n-1))
    (i : square m ⊆ D) (j : Depth D c b d a) (k : 0 < a)
    {L : ℕ} (o : D ⊆ square (L*a)) (N : ℕ) :
    (∑' u, law s (firstFail s D c U (maskOf c V) r m b n N u)) ≤
      K * ENNReal.ofReal (Grid.factor L * conductance s a) :=
  first_bad j k o (fun u => restrict (h u) (first_collision net t i))

theorem OuterCover.bound (h : OuterCover s D c V U r b K)
    (net : Network (region D c)) (t : square (b+1) ⊆ D) (N : ℕ) :
    (∑' u, law s (nextFail s D c U (maskOf c V) r b N u)) ≤ K :=
  next_bad (fun u => restrict (h u) (next_collision net t))


end Seal
end Account
end Room
end Trace
end Toth
