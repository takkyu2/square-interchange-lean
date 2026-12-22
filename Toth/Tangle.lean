module

public import Toth.Reroute
public import Toth.ClockPlan

/-! From a change of two time-zero gates to the virtual transposition on every exterior marked orbit. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

open Marks Excursion MeasureTheory

variable {s : ℝ} {ω ξ : Sample} {D : Finset Site} {C : Set Site} {x y a b : Site}
  {p q r : Point} {τ : Point → Point} {π : Site → Site} {B : Set Site}

def slot (B : Set Site) := {p | timeZero p ∧ p.1 ∈ B}

def Natural (τ : Point → Point) (f : Site → Site) : Prop :=
  (∀ x, τ (base x) = base (f x)) ∧ (∀ p, ¬timeZero p → τ p = p)

theorem Leg.first_time (j : ∀ p, ¬timeZero p → τ p = p) (k : Leg s ω q r)
    (e : τ p = q) (u : timeZero r) :
    Arrival (guide s ω τ) {p | timeZero p} p r := by
  induction k generalizing p with
  | last h => exact .last (show Hop s ω (τ p) _ by rwa [e]) u
  | head h f _ ih => exact .head (show Hop s ω (τ p) _ by rwa [e]) f (ih (j _ f) u)

theorem Natural.first (g : Natural τ π) (m : ∀ i, Regular (ω i)) (s : ℝ) (x : Site) :
    Arrival (guide s ω τ) {p | timeZero p} (base x) (base ((plane s ω ∘ π) x)) :=
  Leg.first_time g.2 (period_leg m s (π x)) (g.1 x) ⟨rfl,rfl⟩

theorem outside_return (g : Natural τ π) (m : ∀ i, Regular (ω i)) :
    Arrival (guide s ω τ) (slot B) (base a) (base b) ↔
      Arrival (graph (plane s ω ∘ π)) B a b := by
  let H := guide s ω τ
  let V := {p | timeZero p}
  have e : slot B ⊆ V := fun _ f => f.1
  rw [refine_iff e]
  have eq (p q) (h : Arrival H V p q) (u : timeZero p) :
      q = base ((plane s ω ∘ π) p.1) := by
    have f := g.first m s p.1
    rw [← eq_base u] at f
    exact h.unique f fun _ _ _ k l => Hop.unique k l
  constructor
  · intro k
    suffices t : ∀ p q, Arrival (Arrival H V) (slot B) p q → timeZero p →
        Arrival (graph (plane s ω ∘ π)) B p.1 q.1 from t _ _ k ⟨rfl,rfl⟩
    intro p q h
    induction h with
    | last k u => exact fun w => .last (congrArg Prod.fst (eq _ _ k w).symm) u.2
    | @head p q r k u _ ih =>
      exact fun w => .head (q := q.1) (congrArg Prod.fst (eq _ _ k w).symm)
        (fun z => u ⟨k.mem,z⟩) (ih k.mem)
  intro k
  refine k.map_on (V := Set.univ) (f := base) (fun z => ⟨fun h => ⟨⟨rfl,rfl⟩,h⟩,And.right⟩)
    ?_ (Set.mem_univ _)
  rintro t _ u h
  change (plane s ω ∘ π) t = u at h
  exact ⟨h ▸ g.first m s t,Set.mem_univ _⟩

theorem natural_plain : Natural id id := ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem natural_swap (x y : Site) : Natural (Equiv.swap (base x) (base y)) (Equiv.swap x y) := by
  constructor
  · intro z
    have f (u v : Site) : base u = base v ↔ u = v :=
      ⟨fun h => congrArg Prod.fst h,congrArg base⟩
    simp only [Equiv.swap_apply_def,f]
    split_ifs <;> rfl
  intro p e
  exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact e ⟨rfl,rfl⟩)
    (by rintro rfl; exact e ⟨rfl,rfl⟩)

theorem point_ext {ρ : Site → Site} {η : Mask}
    (e : η a = true → ∀ b, Arrival (graph π) {x | η x = true} a b ↔
      Arrival (graph ρ) {x | η x = true} a b) :
    point π η a true = point ρ η a true := by
  have s {f g : Site → Site} (h : η a = true → ∀ b,
      Arrival (graph f) {x | η x = true} a b → Arrival (graph g) {x | η x = true} a b)
      (k : point f η a true ≠ a) : point g η a true = point f η a true := by
    obtain ⟨i,t⟩ := moved_iff.mp k
    have u := h t.2.1 (f^[i+1] a) (iterator.mpr
      ⟨i,rfl,t.2.2.2,fun j l => Bool.eq_false_iff.mp (t.2.2.1 j l)⟩)
    obtain ⟨n,r,m,d⟩ := iterator.mp u
    have a' : Arc g η a n := ⟨⟨t.2.1,fun j l => Bool.eq_false_iff.mpr (d j l)⟩,r.symm ▸ m⟩
    rw [a'.end_eq,r,t.point_eq]
  by_cases f : point π η a true = a
  · by_cases g : point ρ η a true = a
    · rw [f,g]
    exact s (fun h k => (e h k).mpr) g
  exact (s (fun h k => (e h k).mp) f).symm


theorem Changed.on_marks (h : Changed s D C (base x) (base y) ω ξ) (e : Skin s D C ω ξ)
    (hx : x ∈ D) (hy : y ∈ D) (cx : x ∈ C) (cy : y ∈ C)
    (m : ∀ i, Regular (ω i)) (n : ∀ i, Regular (ξ i)) {η : Mask} (d : η ∈ dark D) (a : Site) :
    point (plane s ξ) η a true = point (switched (plane s ω) x y) η a true := by
  have px : port s ω D C (base x) := .inl ⟨hx,cx,rfl,rfl⟩
  have py : port s ω D C (base y) := .inl ⟨hy,cy,rfl,rfl⟩
  have j (z) (f : free D C z) : Equiv.swap (base x) (base y) z = z :=
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact f.2 ⟨rfl,rfl⟩ cx)
      (by rintro rfl; exact f.2 ⟨rfl,rfl⟩ cy)
  let B := {z | η z = true}
  have v : slot B ⊆ border s ω D C := by
    intro p hp
    refine .inl ⟨fun k => Bool.false_ne_true ((d _ k).symm.trans hp.2),?_⟩
    rw [eq_base hp.1]
    simp [Valid,base]
  apply point_ext
  intro u b
  exact (outside_return natural_plain n (B := B)).symm.trans
    ((h.transfer e px py j v (r := base a) ⟨⟨rfl,rfl⟩,u⟩ (base b)).symm.trans
      (outside_return (natural_swap _ _) m))

theorem changed_implements {J : Finset Edge} {K : Kernel}
    (hx : x ∈ D) (hy : y ∈ D) (cx : x ∈ C) (cy : y ∈ C)
    (h : ∀ᵐ z ∂pairLaw s, K z ≠ 0 →
      Skin s D C z.1 (replace J z.1 z.2) ∧ Changed s D C (base x) (base y) z.1 (replace J z.1 z.2))
    (hs : 0 < s) : Implements s x y J D K := by
  have mf : MeasurePreserving Prod.fst (pairLaw s) (law s) := measurePreserving_fst
  have m := mf.quasiMeasurePreserving.ae (ae_regular s hs)
  have n := (Refresh.swap_mp s J).quasiMeasurePreserving.ae m
  filter_upwards [h,m,n] with z f g k
  intro u η d a
  exact (f u).2.on_marks (f u).1 hx hy cx cy g k d a

end Room
end Trace
end Toth
