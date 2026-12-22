module

public import Toth.Exteriors
public import Toth.Excursion

/-! Replacing a tangle in the infinite volume path relation. Exterior endpoints are tested at the full port set. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

open Excursion

variable {s : ℝ} {ω ξ : Sample} {D : Finset Site} {C : Set Site} {x y : Site}
  {p q r : Point} {τ : Point → Point} {M : Set Point}

def border (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) :=
  {p : Point | (p.1 ∉ D ∧ Valid ω p) ∨ port s ω D C p}

def guide (s : ℝ) (ω : Sample) (τ : Point → Point) (p q : Point) := Hop s ω (τ p) q

def Exit (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site)
    (τ : Point → Point) := Arrival (guide s ω τ) (border s ω D C)

theorem crosses_in (h : Hop s ω p q) (e : p.1 ∉ D) (a : q.1 ∈ D) :
    port s ω D C q := by
  have hv := h.valid
  rcases h.2 with ⟨_,rfl⟩|⟨t,_,rfl⟩
  · exact (e a).elim
  exact port_of_tick hv rfl h.1 a (by simpa [mirror,jump] using e)

theorem inside_hop (h : Hop s ω p q) (e : p.1 ∈ D) (a : free D C q) :
    q ∉ border s ω D C := by
  rintro (n | ⟨_,c,b⟩ | ⟨i,t,_,_,d,rfl⟩)
  · exact n.1 a.1
  · exact a.2 b c
  exact blocked (a := real ω) d h e

theorem shut (v : Valid ω p) (h : ¬free D C p) : p ∈ border s ω D C := by
  by_cases a : p.1 ∈ D
  · have b : timeZero p := by_contra fun e => h ⟨a,fun w => (e w).elim⟩
    exact .inr (.inl ⟨a,by_contra (fun e => h ⟨a,fun _ => e⟩),b⟩)
  exact .inl ⟨a,v⟩

theorem Trip.exit (m : Trip s ω D C r q) (e : r.1 ∈ D) (b : ¬free D C q)
    (j : ∀ z, free D C z → τ z = z) (v : τ p = r) :
    Exit s ω D C τ p q := by
  induction m generalizing p with
  | last h => exact .last (show Hop s ω (τ p) _ by rwa [v]) (shut h.valid b)
  | head h f _ ih =>
    exact .head (show Hop s ω (τ p) _ by rwa [v]) (inside_hop h e f)
      (ih f.1 b (j _ f))

theorem Exit.determined (h : Exit s ω D C τ p q) (k : port s ω D C (τ p))
    (j : ∀ z, free D C z → τ z = z) : q = dest s ω D C (τ p) :=
  h.unique (k.destination.2.exit k.inside k.stop j rfl) fun _ _ _ a b => Hop.unique a b

theorem Exit.outside (h : Hop s ω (τ p) q) (a : (τ p).1 ∉ D) : Exit s ω D C τ p q :=
  .last h (by
    by_cases v : q.1 ∈ D
    · exact .inr (crosses_in h a v)
    exact .inl ⟨v,h.valid⟩)

def Skin (s : ℝ) (D : Finset Site) (C : Set Site) (ω ξ : Sample) : Prop :=
  (∀ p, port s ω D C p ↔ port s ξ D C p) ∧
  (∀ p : Point, p.1 ∉ D → (Valid ω p ↔ Valid ξ p)) ∧
  ∀ p q, p.1 ∉ D → Valid ω p → (Hop s ω p q ↔ Hop s ξ p q)

theorem port.swap_mem (h : port s ω D C p) (a : port s ω D C q) (b : port s ω D C r) :
    port s ω D C (Equiv.swap q r p) := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

theorem swap_out (a : port s ω D C q) (b : port s ω D C r) (e : p.1 ∉ D) :
    Equiv.swap q r p = p :=
  Equiv.swap_apply_of_ne_of_ne (by rintro rfl;exact e a.inside) (by rintro rfl;exact e b.inside)

theorem Changed.border_eq (h : Changed s D C p q ω ξ) (e : Skin s D C ω ξ)
    (a : port s ω D C p) (b : port s ω D C q)
    (j : ∀ z, free D C z → Equiv.swap p q z = z)
    (m : r ∈ border s ω D C) (t : Point) :
    Exit s ω D C (Equiv.swap p q) r t ↔ Exit s ξ D C id r t := by
  rcases m with ⟨k,vp⟩|k
  · have eq := swap_out a b k
    constructor
    · intro z
      cases z with
      | last u v =>
        have i : Hop s ω r t := by simpa [guide,eq] using u
        exact Exit.outside ((e.2.2 r t k vp).mp i) k
      | head u v _ =>
        have f := Exit.outside (D := D) (C := C) (τ := Equiv.swap p q) (p := r) u (by rwa [eq])
        exact (v f.mem).elim
    intro z
    cases z with
    | last u v =>
      exact Exit.outside (by rw [eq];exact (e.2.2 _ _ k vp).mpr u) (by rwa [eq])
    | head u v _ =>
      exact (v (Exit.outside (τ := id) (p := r) (C := C) u k).mem).elim
  have i := k.swap_mem a b
  have f := (e.1 r).mp k
  have m := h r k
  constructor
  · intro z
    rw [z.determined i j,← m]
    exact f.destination.2.exit f.inside f.stop (fun _ _ => rfl) rfl
  intro z
  rw [z.determined f (fun _ _ => rfl),id,m]
  exact i.destination.2.exit i.inside i.stop j rfl

theorem Changed.transfer (h : Changed s D C p q ω ξ) (e : Skin s D C ω ξ)
    (a : port s ω D C p) (b : port s ω D C q)
    (j : ∀ z, free D C z → Equiv.swap p q z = z)
    (m : M ⊆ border s ω D C) (u : r ∈ M) (t : Point) :
    Arrival (guide s ω (Equiv.swap p q)) M r t ↔ Arrival (guide s ξ id) M r t := by
  have w : border s ω D C = border s ξ D C := by
    ext z
    exact or_congr (and_congr_right (fun h => e.2.1 z h)) (e.1 z)
  have n := m.trans w.subset
  exact ⟨fun k => refine_congr m n (fun _ l t => (h.border_eq e a b j l t).mp) k (m u),
    fun k => refine_congr n m (fun _ l t => (h.border_eq e a b j (w.symm.subset l) t).mpr)
      k (n u)⟩


theorem skin_of_outside (h : ∀ i : ℕ, ∀ x ∉ D, ∀ e, adjacent x e → ω i e = ξ i e)
    (s : ℝ) (C : Set Site) : Skin s D C ω ξ := by
  have a (p : Point) (e : p.1 ∉ D) : Valid ω p ↔ Valid ξ p :=
    ⟨Pace.read_valid (h _ _ e),Pace.read_valid (fun _ g => (h _ _ e _ g).symm)⟩
  refine ⟨?_,a,fun p q g v => ⟨Pace.read_hop (h _ _ g) v,
    Pace.read_hop (fun _ k => (h _ _ g _ k).symm) ((a _ g).mp v)⟩⟩
  intro p
  refine or_congr_right (exists_congr fun i => exists_congr fun t => and_congr_right fun _ => ?_)
  apply and_congr_left
  intro d
  have f : adjacent (src D t.1) t.1 := by unfold src adjacent; split <;> simp
  unfold occurs
  rw [h i _ d.1.1 _ f]

end Room
end Trace
end Toth
