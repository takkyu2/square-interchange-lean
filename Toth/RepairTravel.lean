module

public import Toth.FastPrices
public import Toth.ParentCodes

/-! Time-zero visits are bounded by the union of the visited rooms. Multiple passages through a repaired room need only one volume bound. -/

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

open Ear Pace Renewal Renewal.Layout Renewal.KeyEdit
variable {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {C : Set Site}
  {lab : Site → Site} {p q z : Point} {x y w : Site} {l m n j k i r h d a N M : ℕ}
  {P Q F G : Route} {v : Choice} {A B H U V : Finset Site} {u t b e : List Point}
  {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {z₀ : Point × Point} {R₀ R₁ : Event} {τ : Survey L}


def contained (lab : Site → Site) (A : Finset Site) (u : List Point) :=
  ∀ p ∈ u, unit lab p ∈ A

theorem contained.mono (f : contained lab A u) (h : A ⊆ B) : contained lab B u :=
  fun _ e => h (f _ e)

theorem contained.append (f : contained lab A u) (h : contained lab A t) :
    contained lab A (u++t) :=
  fun _ j => (List.mem_append.mp j).elim (f _) (h _)

theorem contained.sub (f : contained lab A u) (h : t.Sublist u) : contained lab A t :=
  fun _ e => f _ (h.subset e)

theorem contained.resides (f : contained lab A u) (c : Pace.Visits (zone D lab) u t) :
    ∀ p ∈ t, p.1 ∈ A.biUnion (area D lab) := by
  induction c with
  | nil => simp
  | cons _ g _ ih =>
    intro p m
    rcases List.mem_append.mp m with b|b
    · exact Finset.mem_biUnion.mpr ⟨_,f _ (.head _),g _ b⟩
    exact ih (fun x e => f _ (.tail _ e)) p b

theorem contained.laps_le (f : contained lab A u) (c : Pace.Visits (zone D lab) u t)
    (v : t.Nodup) (a : ∀ i, (area D lab i).card ≤ k) : laps t ≤ A.card * k := by
  refine (residents v (f.resides c)).trans (Finset.card_biUnion_le.trans ?_)
  exact (Finset.sum_le_sum (fun i _ => a i)).trans (by simp)

theorem forward_bound (f : Starts s ω D C lab p P) (w : P.terminal = base y)
    (m : y ∈ D) (h : ¬timeZero p) (a : ∀ i, (area D lab i).card ≤ k)
    (d : P.letters = u ++ z::t) (e : ∀ x ∈ zone D lab z, Deep D n x)
    (c : contained lab A P.letters) (c' : contained lab B u)
    (g : A.card*k+1 ≤ j) (r : B.card*k+1 ≤ l) :
    (p,y) ∈ registry s ω D n l j := by
  have u₀ := f.1
  obtain ⟨L,v,o,f⟩ := f.recorded
  have y' := c.laps_le f o a
  rw [d] at f
  obtain ⟨i,r',v',d',b',_,nx,w'⟩ := f.atLetter
  rw [w] at v
  subst L
  obtain ⟨o₁,_,_⟩ := List.nodup_append'.mp (List.nodup_append'.mp o).1
  obtain ⟨z',l',rfl⟩ := List.exists_cons_of_ne_nil nx
  exact forward_registry v (outer_in u₀ h)
    (show _ = i ++ z'::(l'++v') by simp) (e _ (w' _ (.head _))) m
    (by omega) ((Nat.succ_le_succ (c'.laps_le b' o₁ a)).trans r)

theorem reverse_bound (l' : ∀ i, Injective (Slots.time (ω i)))
    (f : Starts s ω D C lab (base x) P) (w : P.terminal.1 ∉ D)
    (a : ∀ i, (area D lab i).card ≤ k)
    (d : P.letters = u ++ z::t) (e : ∀ x ∈ zone D lab z, Deep D n x)
    (c : contained lab A P.letters) (c' : contained lab B t)
    (g : A.card*k+1 ≤ j) (r : B.card*k+1 ≤ l) :
    (Reverse.turn s P.terminal,x) ∈ registry s (Reversal.backward s ω) D n l j := by
  obtain ⟨L,v,o,b⟩ := f.recorded
  have y' := c.laps_le b o a
  rw [d] at b
  obtain ⟨i,r',v',d',_,b',nx,w'⟩ := b.atLetter
  subst L
  obtain ⟨_,o₁,_⟩ := List.nodup_append'.mp o
  obtain ⟨z',r₀,t₀⟩ := List.exists_cons_of_ne_nil (show r'.reverse ≠ [] by simpa)
  have j₀ : r' = r₀.reverse ++ [z'] := by simpa using congrArg List.reverse t₀
  subst r'
  exact reverse_registry l' v (outer_out f w)
    (show _ = (i ++ r₀.reverse) ++ z'::v' by simp) (e _ (w' _ (by simp))) f.1.inside
    (by omega) ((c'.laps_le b' o₁ a).trans (by omega))

def units (lab : Site → Site) (P : Route) := (P.letters.map (unit lab)).toFinset

theorem unit_size (lab : Site → Site) (P : Route) : (units lab P).card ≤ P.letters.length :=
  (List.toFinset_card_le _).trans (List.length_map ..).le

theorem units_cover (lab : Site → Site) (P : Route) : contained lab (units lab P) P.letters :=
  fun _ m => List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem pieces_bill {bad : Point → Prop} (inside : ∀ z, bad z → unit lab z ∈ U)
    (l' : ∀ i, Injective (Slots.time (ω i)))
    (a : ∀ i, (area D lab i).card ≤ k)
    (f : Room.port s ω D C (base x)) (u₀ : Room.port s ω D C p)
    (i : inlet P = .inl (base x)) (q₀ : inlet Q = .inl p)
    (w : P.terminal = base y) (o : Q.terminal.1 ∉ D) (m : y ∈ D) (v : ¬timeZero p)
    (e : ∀ z ∈ P.letters, ∀ z' ∈ zone D lab z, Deep D n z')
    (h : (P.letters.length+(Q.letters.length+U.card))*k+1 ≤ j)
    (r : (Q.letters.length+U.card)*k+1 ≤ l)
    (t : Pieces lab bad (routes s ω D C lab) P Q true) :
    ω ∈ bill s D n l j (p,x,y) := by
  obtain ⟨p₁,q₁,u,b,c,r₁,t₁,o₁,o₂,d,h₁,d₁,d₂,d₃,d₄,H⟩ := t
  obtain ⟨⟨v',a'⟩,w',b',hit⟩ : Permit bad (routes s ω D C lab) b (Ear.tip Q t₁) ∧
    Detour (unit lab) bad (routes s ω D C lab) c (Ear.tip P r₁) (unit lab b) := H
  let F : Route := ⟨u ++ ((b::v') ++ t₁),Q.terminal⟩
  let G : Route := ⟨q₁ ++ ((c::w') ++ r₁),P.terminal⟩
  have i₁ : Starts s ω D C lab (base x) F := by
    refine ⟨f,a'.glue d₄ d₁,?_⟩
    change source (u ++ ((b::v') ++ t₁)) _ = _
    rw [source_append]
    exact h₁.trans i
  have i₂ : Starts s ω D C lab p G := by
    refine ⟨u₀,b'.glue d₃ d₂,?_⟩
    change source (q₁ ++ ((c::w') ++ r₁)) _ = _
    rw [source_append]
    exact o₂.inlet.symm.trans q₀
  let B := units lab Q ∪ U
  let A := units lab P ∪ B
  have t₀ : B.card ≤ Q.letters.length + U.card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add (unit_size ..) le_rfl)
  have p₀ : A.card ≤ P.letters.length + (Q.letters.length + U.card) :=
    (Finset.card_union_le ..).trans (Nat.add_le_add (unit_size ..) t₀)
  have full := (Nat.succ_le_succ (Nat.mul_le_mul_right k p₀)).trans h
  have short := (Nat.succ_le_succ (Nat.mul_le_mul_right k t₀)).trans r
  have pA : contained lab A P.letters := (units_cover _ _).mono Finset.subset_union_left
  have qB : contained lab B Q.letters := (units_cover _ _).mono Finset.subset_union_left
  have fB : contained lab B (b::v') :=
    fun z h => Finset.mem_union_right _ (inside z (a'.2 z h))
  have gB : contained lab B (c::w') :=
    fun z h => Finset.mem_union_right _ (inside z (b'.2 z h))
  have fA : contained lab A F.letters :=
    (pA.sub (d.trans o₁.sub.1)).append ((fB.append (qB.sub o₂.sub.2)).mono Finset.subset_union_right)
  have gA : contained lab A G.letters :=
    ((qB.sub o₂.sub.1).mono Finset.subset_union_right).append
      ((gB.mono Finset.subset_union_right).append (pA.sub o₁.sub.2))
  obtain ⟨z,y',z'⟩ := List.mem_map.mp hit
  obtain ⟨α,β,d'⟩ := List.append_of_mem y'
  have sh : contained lab B α := gB.sub (by rw [d'];exact List.sublist_append_left ..)
  have last : contained lab B v' := fun z h => fB _ (.tail _ h)
  have b₀ := e b o₁.head_mem
  have z₀ : zone D lab z = zone D lab b := congrArg (area D lab) z'
  exact ⟨forward_bound i₂ w m v a (z := z) (u := q₁ ++ α) (t := β ++ r₁) (by simp [G,d'])
      (by rw [z₀];exact b₀) gA ((qB.sub o₂.sub.1).append sh) full short,
    _,reverse_bound l' i₁ o a (u := u) (z := b) rfl b₀ fA
      (last.append (qB.sub o₂.sub.2)) full short⟩

end Sprint
end Tube
end Account
end Room
end Trace
end Toth
