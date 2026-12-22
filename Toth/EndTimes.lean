module

public import Toth.EarlyVisits

/-! Elapsed periods on the two end fragments of a path, measured on the same clock realization. -/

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


open Reversal Reverse Pace
variable {L A B : List Point}

theorem charged_turn (a : p.2.1 < pieces s) : charge (Reverse.turn s p) = charge p := by
  rcases p with ⟨x,i,_|t⟩
  · change i < pieces s at a
    simp [charge,timeZero,Reverse.turn,boundary]
    split_ifs <;> omega
  simp [charge,timeZero,Reverse.turn]

theorem backwards (e : ∀ i, Injective (Slots.time (ω i))) (t : Trail s ω D C p q L)
    (v : Valid ω p) (m : (mirror p).1 ∈ D) :
    Track s (backward s ω) D (Reverse.turn s q) (Reverse.turn s p) (laps L) := by
  induction t with
  | last a h =>
    have g := Track.snoc Track.nil (Reverse.step e h v) (U := (D:Set Site)) (show (Reverse.turn s _).1 ∈ D from m)
    simpa [laps,charged_turn h.1] using g
  | head a h _ _ ih =>
    have g := Track.snoc (ih h.valid (by rwa [(Reverse.pair h).1])) (Reverse.step e h v) m
    simpa [laps,charged_turn h.1,add_comm] using g

theorem reverse_tip (e : ∀ i, Injective (Slots.time (ω i))) (t : Trail s ω D C p q L)
    (v : Valid ω p) (d : L = A ++ z::B) :
    ∃ r : Point, r.1 = z.1 ∧ Track s (backward s ω) D (Reverse.turn s q) r (laps B) := by
  induction t generalizing A with
  | @last p q a h =>
    cases A with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj d
      exact ⟨Reverse.turn s q,(Reverse.pair h).1,by simp [laps];exact .nil⟩
    | cons => simp at d
  | @head p u q l a h _ t ih =>
    cases A with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj d
      exact ⟨Reverse.turn s u,(Reverse.pair h).1,backwards e t h.valid (by rwa [(Reverse.pair h).1])⟩
    | cons => exact ih h.valid (List.cons.inj d).2

theorem forward_tip (t : Trail s ω D C p q L) (d : L = A ++ z::B) :
    ∃ i, Track s ω D p z i ∧ i + charge p = laps A + charge z := by
  induction t generalizing A with
  | last =>
    cases A with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj d
      exact ⟨_,.nil,rfl⟩
    | cons => simp at d
  | head _ h k _ ih =>
    cases A with
    | nil =>
      obtain rfl := (List.cons.inj d).1
      exact ⟨_,.nil,rfl⟩
    | cons a A =>
      obtain ⟨rfl,f⟩ := List.cons.inj d
      obtain ⟨i,j,r⟩ := ih f
      refine ⟨_,Track.concat (.snoc .nil h k.1) j,?_⟩
      simp only [laps,List.map_cons,List.sum_cons] at *
      omega


def Deep (D : Finset Site) (n : ℕ) (x : Site) :=
  ∀ {s ω p}, Room.port s ω D ∅ p → ∃ d, coord d p.1 + 2*(n:ℤ) ≤ coord d x

theorem forward_registry (t : Trail s ω D C p (base y) L) (v : Room.port s ω D ∅ p)
    (d : L = A ++ z::B) (a : Deep D n z.1)
    (m : y ∈ D) (h : laps L + 1 ≤ j) (k : laps A + 1 ≤ l) :
    (p,y) ∈ registry s ω D n l j := by
  obtain ⟨i,f,g⟩ := forward_tip t d
  obtain ⟨r,w,e⟩ := t.track m
  rw [charge_base] at e
  have r' : charge z ≤ 1 := by unfold charge;split <;> simp
  exact registered.mpr ⟨feet_mem.mpr ⟨v,z,i,show i ≤ l by omega,f,a v⟩,
    Finset.mem_filter.mpr ⟨m,r,by omega,w⟩⟩

theorem reverse_registry (e : ∀ i, Injective (Slots.time (ω i)))
    (t : Trail s ω D C (base x) q L) (v : Room.port s ω D ∅ (mirror q))
    (d : L = A ++ z::B) (a : Deep D n z.1)
    (m : x ∈ D) (h : laps L ≤ j) (k : laps B ≤ l) :
    (Reverse.turn s q,x) ∈ registry s (backward s ω) D n l j := by
  have w := backward_port v
  have u : Valid ω (base x) := by simp [Valid,base]
  obtain ⟨r,f,g⟩ := reverse_tip e t u d
  refine registered.mpr ⟨feet_mem.mpr ⟨w,r,laps B,k,g,by rw [f];exact a w⟩,
    Finset.mem_filter.mpr ⟨m,_,h,?_⟩⟩
  simpa [Reverse.turn,base,mirror,boundary] using backwards e t u m

theorem outer_in (a : Room.port s ω D C p) (t : ¬timeZero p) :
    Room.port s ω D ∅ p := by
  rcases a with v|e
  · exact (t v.2.2).elim
  exact .inr e

theorem outer_out (a : Starts s ω D C c p P) (t : P.terminal.1 ∉ D) :
    Room.port s ω D ∅ (mirror P.terminal) := by
  rw [a.end_eq] at *
  have h := a.1.destination.1
  rcases h with ⟨v,_,e⟩|w
  · apply False.elim
    apply t
    have j : mirror (mirror (dest s ω D C p)) = mirror (dest s ω D C p) := by
      rw [eq_base e,mirror_base]
    rw [mirror_mirror] at j
    rwa [j]
  exact .inr w

theorem forward_record (t : Starts s ω D C c p P) (w : P.terminal = base y)
    (m : y ∈ D) (h : ¬timeZero p) (a : ∀ q, (zone D c q).card ≤ k)
    {r v : List Point} (d : P.letters = r ++ z::v) (e : ∀ x ∈ zone D c z, Deep D n x)
    (g : P.letters.length*k+1 ≤ j) (b : r.length*k+1 ≤ l) :
    (p,y) ∈ registry s ω D n l j := by
  obtain ⟨L,u,o,f⟩ := t.recorded
  have y' := (f.cost o a)
  rw [d] at f
  obtain ⟨i,r',v',d',b',_,nx,w'⟩ := f.atLetter
  rw [w] at u
  subst L
  obtain ⟨o₁,_,_⟩ := List.nodup_append'.mp (List.nodup_append'.mp o).1
  obtain ⟨z',l',rfl⟩ := List.exists_cons_of_ne_nil nx
  exact forward_registry u (outer_in t.1 h)
    (show _ = i ++ z'::(l'++v') by simp) (e _ (w' _ (.head _))) m
    (by omega) ((Nat.succ_le_succ (b'.cost o₁ a)).trans b)

theorem reverse_record (l' : ∀ i, Injective (Slots.time (ω i)))
    (t : Starts s ω D C c (base x) P) (w : P.terminal.1 ∉ D)
    (a : ∀ q, (zone D c q).card ≤ k)
    {r v : List Point} (d : P.letters = r ++ z::v) (e : ∀ x ∈ zone D c z, Deep D n x)
    (g : P.letters.length*k ≤ j) (b : v.length*k ≤ l) :
    (Reverse.turn s P.terminal,x) ∈ registry s (backward s ω) D n l j := by
  obtain ⟨L,u,o,f⟩ := t.recorded
  have y' := f.cost o a
  rw [d] at f
  obtain ⟨i,r',v',d',_,b',nx,w'⟩ := f.atLetter
  subst L
  obtain ⟨_,o₁,_⟩ := List.nodup_append'.mp o
  obtain ⟨z',r₀,t₀⟩ := List.exists_cons_of_ne_nil (show r'.reverse ≠ [] by simpa)
  have j₀ : r' = r₀.reverse ++ [z'] := by simpa using congrArg List.reverse t₀
  subst r'
  exact reverse_registry l' u (outer_out t w)
    (show _ = (i ++ r₀.reverse) ++ z'::v' by simp) (e _ (w' _ (by simp))) t.1.inside
    (y'.trans g) ((b'.cost o₁ a).trans b)



variable {keep : Point → Bool}

theorem exchange_bill (l' : ∀ i, Injective (Slots.time (ω i)))
    (a : ∀ q, (zone D c q).card ≤ k)
    (t : Exchange (unit c) keep P Q F G) (w : P.terminal = base y)
    (b : Q.terminal.1 ∉ D) (m : y ∈ D) (v : ¬timeZero p)
    (f : Starts s ω D C c (base x) F) (g : Starts s ω D C c p G)
    (e : ∀ z ∈ P.letters, ∀ u ∈ zone D c z, Deep D n u)
    (h : (P.letters.length+Q.letters.length)*k+1 ≤ j) (r : Q.letters.length*k+1 ≤ l) :
    ω ∈ bill s D n l j (p,x,y) := by
  have o := t.perm.length_eq
  rw [List.length_append,List.length_append] at o
  obtain ⟨p',z,t',q',z',v',i,a',b',rfl,rfl⟩ := t
  have y' := e z (by simp [i])
  have c' : zone D c z' = zone D c z := by rw [zone,zone,b'.2.2.unit]
  have z₀ : q'.length*k+1 ≤ l ∧ v'.length*k ≤ l := by
    rw [a',List.length_append,List.length_cons,add_mul,add_mul] at r
    omega
  refine ⟨forward_record g w m v a (r := q') (z := z') (v := t') rfl
    (by rw [c'];exact y') ?_ z₀.1,
    _,reverse_record l' f b a (r := p') (z := z) (v := v') rfl y' ?_ z₀.2⟩ <;>
    rw [o,add_mul] at h <;> omega


end Sprint
end Tube
end Account
end Room
end Trace
end Toth
