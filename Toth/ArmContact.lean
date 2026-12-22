module

public import Toth.Players

/-! At every offered pair the shortened internal route must meet the external route inside the protected region. -/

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


open Ear Pace Seal
variable {A B : List Point} {N : ℝ} {V : Finset Point → I → Bool}

def Compact (D : Finset Site) (c : Site → I) (m : ℕ) :=
  ∀ x ∈ D, ∀ y ∈ D, c x = c y → span x y ≤ m

theorem touches (h : Trail s ω D C p q A) (b : ¬free D C q)
    (a : Starts s ω D C c p P) :
    {z | ∃ x ∈ A, (x:Point).1 = z} ⊆ touched (unit c) (region D c) P.letters := by
  have j := (h.record b a).2
  have m : Runs ((A.map Prod.fst).map c) (P.letters.map (unit c)) := by rw [List.map_map];exact j
  have l : ∀ z ∈ A.map Prod.fst, z ∈ D := by
    intro z hz
    obtain ⟨u,y,rfl⟩ := List.mem_map.mp hz
    exact h.mem y
  exact fun _ hx => reached m.same l (List.mem_map.mpr hx)

theorem interior_cells (u : Compact D c m) (h : Trail s ω D C p q A)
    (b : ¬free D C q) (a : Starts s ω D C c p P) (e : ∀ v ∈ A, v.1 ∈ pad w m m) :
    touched (unit c) (region D c) P.letters ⊆ pad w m (m+m) := by
  rintro z ⟨i,j,v⟩
  have k := Finset.mem_filter.mp (show z ∈ area D c i from v)
  obtain ⟨r,l,rfl⟩ := List.mem_map.mp (((h.record b a).2.same i).mpr j)
  exact pad_widen (e r l) (u _ (h.mem l) z k.1 k.2.symm)

theorem touch (a : Starts s ω D C c (base x) P) (b : Starts s ω D C c p Q)
    (e : P.terminal = base y) (d : Q.terminal.1 ∉ D)
    (k : ∀ z ∈ pad w m (m+m), z ∈ D ∧ Deep D n z)
    (h : x ∈ first m w) (r : y ∈ last m w) (z : 0 < m) (net : Network (region D c))
    (j : Across m w (sites B Q.terminal))
    (q : Trail s ω D C p Q.terminal B)
    (u : touched (unit c) (region D c) P.letters ⊆ pad w m (m+m))
    {v : I → Bool} {L : List Point} (t : Thin (unit c) v P.letters L) :
    ∃ i ∈ L.map (unit c), i ∈ Q.letters.map (unit c) := by
  let W := touched (unit c) (region D c) L
  obtain ⟨a₀,b₀⟩ := cut_points a e t
  have w' : Walk W x y := by
    have h' := t.thread a.thread
    rw [e] at h'
    exact h'.walk net (empty_subset _) Subset.rfl a₀ b₀
  have g : W ⊆ pad w m (m+m) := (touched_mono (p := L) (q := P.letters) (fun _ h => t.sub.subset h)).trans u
  obtain ⟨y',m,g'⟩ := j.meet z w' h r g
  have j₀ := (k _ (g m)).1
  have e₀ : y' ∈ touched (unit c) (region D c) Q.letters :=
    touches q (fun t => d t.1) b ((show y' = Q.terminal.1 ∨ _ from g').resolve_left
      (fun e => d (e ▸ j₀)))
  obtain ⟨i',o',l'⟩ := e₀
  obtain ⟨i,o,l⟩ := m
  obtain rfl := area_partition D c _ _ _ l l'
  exact ⟨_,o,o'⟩


def MatchAt (s : ℝ) (ω : Sample) (D : Finset Site) (c : Site → I)
    (k l j : ℕ) (p : Point) (x y : Site) (P Q : Route) :=
  ¬timeZero p ∧ x ≠ y ∧ x ∈ D ∧ y ∈ D ∧
    Starts s ω D {x,y} c (base x) P ∧ Starts s ω D {x,y} c p Q ∧
    P.terminal = base y ∧ Q.terminal.1 ∉ D ∧
    (∀ z ∈ P.letters, ∀ u ∈ zone D c z, Deep D k u) ∧
    P.letters.length + Q.letters.length ≤ j ∧ Q.letters.length ≤ l

theorem at_offer (g : 0 < m) (a : 0 < l) (e : ω ∈ offer s D m k l j (p,x,y))
    (u : Compact D c m) (r : Network (region D c))
    (h : Temperate s N l D ω) (t : 1 ≤ N) (b : 8*N ≤ i) :
    ∃ P Q, MatchAt s ω D c k (i*l) (i*(j+l)) p x y P Q ∧
      ∀ v L, Thin (unit c) v P.letters L → ∃ z ∈ L.map (unit c), z ∈ Q.letters.map (unit c) := by
  obtain ⟨q,L,R,w,p₀,p₁,d,d₁,x₁,y₁,g₁,g₂,r₁,r₂,r₃,f₁,f₂,w₁,k₀⟩ := e
  have y' : ¬free D {x,y} (base y) := fun h => h.2 ⟨rfl,rfl⟩ (Or.inr rfl)
  have q' : ¬free D {x,y} q := fun h => d h.1
  have x' : Room.port s ω D {x,y} (base x) := .inl ⟨x₁,Or.inl rfl,rfl,rfl⟩
  obtain ⟨P,hP,tP,_⟩ := r₁.route y' x' c
  obtain ⟨Q,hQ,tQ,_⟩ := g₁.route q' p₀ c
  obtain rfl := tQ
  have cover := interior_cells u r₁ y' hP r₃
  refine ⟨P,Q,⟨p₁,d₁,x₁,y₁,hP,hQ,tP,d,?_,?_⟩,
    fun _ _ j => touch hP hQ tP d k₀ f₁ f₂ g r w₁ g₁ cover j⟩
  · intro z v e a
    exact (k₀ e (cover ⟨_,List.mem_map.mpr ⟨z,v,rfl⟩,a⟩)).2
  have p' := (Nat.cast_le.mpr (r₁.visits y' hP).length).trans (r₁.clock y' x' h t)
  have q₀ := (Nat.cast_le.mpr (g₁.visits q' hQ).length).trans (g₁.clock q' p₀ h t)
  have l₀ : (1:ℝ) ≤ l := by exact_mod_cast a
  have y₀ : (laps L:ℝ) ≤ l := Nat.cast_le.mpr g₂
  have e₀ : (laps R:ℝ) ≤ j := Nat.cast_le.mpr r₂
  have x₀ := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) l)
  have g₀ := mul_le_mul_of_nonneg_left y₀ (zero_le_one.trans t)
  have n₀ := mul_le_mul_of_nonneg_left l₀ (zero_le_one.trans t)
  constructor <;> apply Nat.cast_le (α := ℝ) |>.mp <;> push_cast
  · linarith only [p',q₀,x₀,g₀,n₀,
      mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_left e₀ (zero_le_one.trans t),
      mul_nonneg (zero_le_one.trans t) (Nat.cast_nonneg (α := ℝ) j),
      mul_nonneg (zero_le_one.trans t) (Nat.cast_nonneg (α := ℝ) l)]
  linarith only [q₀,x₀,g₀,n₀,mul_nonneg (zero_le_one.trans t) (Nat.cast_nonneg (α := ℝ) l)]

end Sprint
end Tube
end Account
end Room
end Trace
end Toth
