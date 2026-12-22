module

public import Toth.OpenPrice
public import Toth.Confinement

/-! A forward-only pair of switches. The intermediate event is recorded without the auxiliary inlet. -/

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

def sees (s : ℝ) (D : Finset Site) (c : Site → I) (v : Finset Point → Point → Bool)
    (ω : Sample) := visibility s D cut c v ω

def localizes (D : Finset Site) (c : Site → I) (v : Finset Point → Point → Bool)
    (n : ℕ) :=
  ∀ E x, x ∈ E → x.1 ∈ D → v E x = true → ∃ z ∈ region D c (unit c x), z ∈ square n

def avoids (s : ℝ) (ω : Sample) (D : Finset Site) (c : Site → I)
    (v : Finset Point → Point → Bool) (l : ℕ) :=
  ∀ x, feed s ω D cut c x → sees s D c v ω x = true → x.1 ∉ square (l-1)

def middle (s : ℝ) (D : Finset Site) (c : Site → I) (r b : ℕ) : Set Sample :=
  {ω | ∃ P, Starts s ω D cut c origin P ∧ P.terminal.1 ∉ D ∧
    Rim (touched (unit c) (region D c) P.letters) r b}

def blocked (s : ℝ) (D : Finset Site) (c : Site → I)
    (v : Finset Point → Point → Bool) (a u : Point) : Set Sample :=
  {ω | ∃ P Q, Starts s ω D cut c a P ∧ Starts s ω D cut c u Q ∧
    ¬Contact (unit c) (P.letters.filter (sees s D c v ω)) (Q.letters.filter (sees s D c v ω))}

def closeBy (s : ℝ) (D : Finset Site) (c : Site → I) (b N : ℕ) (Y : Set Sample) (u : Point) :=
  {ω ∈ Y | let t := detect D cut c b (data s D cut c ω)
           u ∈ t ∧ t.card ≤ N}

theorem retained
    (e : Starts s ω D cut c u Q)
    (w : Rings (unit c) (region D c) r m b Q.letters)
    (f : localizes D c v m)
    (t : Exchange (unit c) (sees s D c v ω) P Q F G) :
    Rim (touched (unit c) (region D c) F.letters) r b ∧ Near (unit c) (region D c) m G.letters := by
  obtain ⟨p,x,q,l,y,d,_,h,o,rfl,rfl⟩ := t
  have j := e.read y (by simp [h])
  obtain ⟨z,hz,u⟩ := f _ _ (source_mem.mpr j) j.mem o.2.1
  obtain ⟨l',w,k,c,r⟩ := w.last
  have b : y ∉ w := fun e => c ⟨z,⟨unit _ y,List.mem_map.mpr ⟨_,e,rfl⟩,hz⟩,u⟩
  exact ⟨r.mono (touched_mono fun i hi => List.mem_append_right _
    (List.mem_cons_of_mem _ (other_side (h.symm.trans k) b i hi))),
    z,⟨unit _ y,by simp,hz⟩,u⟩

theorem leading
    (a : Starts s ω D cut c origin P)
    (k : Returner s ω D cut c r m b u) (f : localizes D c v m)
    (i : (detect D cut c m (data s D cut c ω)).card ≤ N) (w : ω ∉ blocked s D c v origin u) :
    Action s D cut c v origin u (closeBy s D c m (N+1) (middle s D c r b) u)
      (data s D cut c ω) := by
  obtain ⟨e,Q,t,out,h⟩ := k
  obtain ⟨F,G,z⟩ := exchange_iff.mpr (by_contra (fun n => w ⟨_,_,a,t,n⟩) :
    Contact (unit c) (P.letters.filter (sees s D c v ω)) (Q.letters.filter (sees s D c v ω)))
  obtain ⟨rim,m⟩ := retained t h f z
  refine deliver a t (different 0 e) z ?_
  intro ξ p q j
  exact ⟨⟨_,p,fun b => out (z.exits.1 ▸ b),rim⟩,detect_mem.mpr ⟨e,_,q,m⟩,
    (Finset.card_le_card (j.limit a.1 t.1 ⟨rfl,rfl⟩ _)).trans
      ((Finset.card_insert_le ..).trans (Nat.succ_le_succ i))⟩


def inbound (s : ℝ) (D : Finset Site) (c : Site → I) (u : Point) : Set Sample :=
  {ω | ¬timeZero u ∧ ∃ Q, Starts s ω D cut c u Q ∧ Q.terminal = origin}

theorem inbound_unique {v : Point} (h : ω ∈ inbound s D c u) (k : ω ∈ inbound s D c v) :
    u = v := by
  obtain ⟨_,_,t,e⟩ := h
  obtain ⟨_,_,g,d⟩ := k
  exact dest_inj s ω D cut t.1 g.1 (by rw [← t.end_eq,← g.end_eq,e,d])

theorem reverse_lead
    (a : Starts s ω D cut c origin P) (e : Starts s ω D cut c u Q)
    (f : localizes D c v b) (g : avoids s ω D c v l)
    (t : Exchange (unit c) (sees s D c v ω) Q P G F) :
    (∃ x ∈ F.letters, x.1 ∉ square (l-1)) ∧ Near (unit c) (region D c) b G.letters := by
  obtain ⟨p,x,q,d,y,r,i,h,o,rfl,rfl⟩ := t
  have j := e.read x (by simp [i])
  obtain ⟨z,hz,k⟩ := f _ _ (source_mem.mpr j) j.mem o.1
  exact ⟨⟨y,by simp,g _ (a.read y (by simp [h])) o.2.1⟩,z,⟨unit _ x,by simp,hz⟩,k⟩

theorem trailing (f : localizes D c v b) (g : avoids s ω D c v l)
    (j : D ⊆ square (n-1)) (i : (detect D cut c b (data s D cut c ω)).card ≤ N)
    (x : ω ∈ middle s D c r b) (y : ω ∈ inbound s D c u)
    (w : ω ∉ blocked s D c v u origin) :
    Action s D cut c v u origin (closeBy s D c b (N+1) (reaches s l \ reaches s n) u)
      (data s D cut c ω) := by
  obtain ⟨P,a,_⟩ := x
  obtain ⟨e,Q,t,back⟩ := y
  obtain ⟨G,F,z⟩ := exchange_iff.mpr (by_contra (fun n => w ⟨_,_,t,a,n⟩) :
    Contact (unit c) (Q.letters.filter (sees s D c v ω)) (P.letters.filter (sees s D c v ω)))
  obtain ⟨⟨x,v',g'⟩,m⟩ := reverse_lead a t f g z
  refine deliver t a (different 0 e).symm z ?_
  intro ξ q p j'
  exact ⟨returned p (z.exits.2.trans back) v' g' j,detect_mem.mpr ⟨e,_,q,m⟩,
    (Finset.card_le_card (j'.limit' t.1 a.1 ⟨rfl,rfl⟩ _)).trans
      ((Finset.card_insert_le ..).trans (Nat.succ_le_succ i))⟩


end Seal
end Account
end Room
end Trace
end Toth
