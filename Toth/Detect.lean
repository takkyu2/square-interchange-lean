module

public import Toth.Rings
public import Toth.Tariff
public import Toth.Unselected

/-! Recognizing the auxiliary input by a visit to a central region in the output ledger. -/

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

open Planar

variable {X Y : Site} {u : Point} {keep : Point → Bool}
  {P Q G G' P' Q' : Route} {f : Point → Point ⊕ Point} {n N : ℕ}

def detect (D : Finset Site) (C : Set Site) (c : Site → I) (n : ℕ) (R : Log) :=
  (keys R).filter fun u => ¬ timeZero u ∧ outer D u ∧ ∃ v : Route,
    Follows (mapOf D C R) v ∧ inlet v = .inl u ∧ Near (unit c) (region D c) n v.letters

theorem detect_mem :
    u ∈ detect D C c n (data s D C c ω) ↔
    ¬timeZero u ∧ ∃ v, Starts s ω D C c u v ∧ Near (unit c) (region D c) n v.letters := by
  rw [detect,Finset.mem_filter,read_map]
  constructor
  · rintro ⟨k,l,h,v,a,b,t⟩
    exact ⟨l,v,⟨outside_port h k,a,b⟩,t⟩
  rintro ⟨h,v,m,t⟩
  exact ⟨source_mem.mpr (m.1.feed_in c),h,external m.1,v,m.2.1,m.2.2,t⟩

theorem different (X : Site) (h : ¬timeZero u) : base X ≠ u := by
  rintro rfl
  exact h ⟨rfl,rfl⟩

theorem detect_mono
    (h : Connect s D C c keep X Y (data s D C c ω) (some u) T)
    (ne : X ≠ Y) (hx : Room.port s ω D C (base X)) (hy : Room.port s ω D C (base Y)) :
    detect D C c n T ⊆ insert u (detect D C c n (data s D C c ω)) := by
  obtain ⟨_,_,k,o,a,_,t⟩ := h.way
  rw [read_map] at t
  have hu := outside_port o k
  intro i hi
  by_cases e : i = u
  · simp [e]
  obtain ⟨m,g,l,v,b,j,d⟩ := Finset.mem_filter.mp hi
  rw [h.same] at m
  obtain ⟨w,r⟩ := (outside_port l m).start c
  have q := Three.rest t (resolved ..) hx hy hu r.1 (fun h => ne (congrArg Prod.fst h))
    a (different X g) (different Y g) (Ne.symm e) r.2.1 r.2.2
  obtain rfl := q.unique b (r.2.2.trans j.symm)
  exact Finset.mem_insert_of_mem (detect_mem.mpr ⟨g,_,r,d⟩)

theorem direct (hp : Starts s ω D {X,Y} c (base X) P) (hq : Starts s ω D {X,Y} c (base Y) Q)
    (ne : X ≠ Y) (e : Exchange (unit c) keep P Q P' Q')
    (back : Log → Finset Point) (n N : ℕ) :
    Supply s D c keep X Y back n N (data s D {X,Y} c ω) := by
  obtain ⟨g,w,_⟩ := e.realize hp.2.1 hq.2.1
    (hp.2.1.pair_nodup hq.2.1 (hp.ne hq (fun k => ne (congrArg Prod.fst k))))
  rw [hp.2.2,hq.2.2] at w
  left
  refine ⟨g,source_mem.mpr (hp.1.feed_in _),source_mem.mpr (hq.1.feed_in _),?_⟩
  rw [read_map]
  exact w

theorem use_relay (hp : Starts s ω D C c (base X) P) (hq : Starts s ω D C c (base Y) Q)
    (ne : X ≠ Y) (hu : Starts s ω D C c u G) (ht : ¬timeZero u)
    (e : Relay (unit c) keep P Q G P' Q' G') (y : Near (unit c) (region D c) n G'.letters)
    (l : (detect D C c n (data s D C c ω)).card ≤ N) :
    let R := data s D C c ω
    ∃ g, Move D c keep X Y (some u) R (mapOf D C R) g ∧
      ∀ T, Connect s D C c keep X Y R (some u) T → mapOf D C T = g →
        u ∈ detect D C c n T ∧ (detect D C c n T).card ≤ N+1 := by
  intro R
  obtain ⟨g,w,_,_,t,_⟩ := e.realize hp.2.1 hq.2.1 hu.2.1
    (hp.2.1.three_nodup hq.2.1 hu.2.1 (hp.ne hq (fun k => ne (congrArg Prod.fst k)))
      (hp.ne hu (different X ht)) (hq.ne hu (different Y ht)))
  rw [hp.2.2,hq.2.2,hu.2.2] at w
  have uR : u ∈ keys R := source_mem.mpr (hu.1.feed_in _)
  refine ⟨g,⟨source_mem.mpr (hp.1.feed_in _),source_mem.mpr (hq.1.feed_in _),uR,
    external hu.1,different X ht,different Y ht,?_⟩,?_⟩
  · unfold R
    rw [read_map]
    exact w
  intro T a k
  subst g
  exact ⟨Finset.mem_filter.mpr ⟨a.same.symm ▸ uR,ht,external hu.1,_,t,
    e.inlets.2.2.trans hu.2.2,y⟩,(Finset.card_le_card (detect_mono a ne hp.1 hq.1)).trans
      ((Finset.card_insert_le ..).trans (Nat.succ_le_succ l))⟩


variable {r m b : ℕ}

structure Geometry (D : Finset Site) (c : Site → I) (keep : Point → Bool) (r m b : ℕ) :
    Prop where
  net : Network (region D c)
  small : ∀ p : Point, p.1 ∈ D → keep p = false → region D c (unit c p) ⊆ square r
  inner : ↑(square m) ⊆ (D : Set Site)
  outer : ↑(square b) ⊆ (D : Set Site)

def Returner (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (c : Site → I)
    (r m b : ℕ) (u : Point) : Prop :=
  ¬ timeZero u ∧ ∃ g : Route, Starts s ω D C c u g ∧ g.terminal.1 ∉ D ∧
    Rings (unit c) (region D c) r m b g.letters

theorem Geometry.hidden (j : Geometry D c keep r m b) (h : Starts s ω D C c p G) :
    Conceals (unit c) (region D c) keep r G.letters :=
  fun i a => j.small i (h.read i a).mem

theorem Geometry.supply (j : Geometry D c keep r m b)
    (Xr : X ∈ square r) (Yr : Y ∈ square r) (hx : X ∈ D) (hy : Y ∈ D) (ne : X ≠ Y)
    (e : Both s ω D X Y) {F : Finset Point} (k : n ≤ F.card)
    (h : ∀ u ∈ F, Returner s ω D {X,Y} c r m b u)
    (l : (detect D {X,Y} c b (data s D {X,Y} c ω)).card ≤ N) :
    Supply s D c keep X Y (detect D {X,Y} c b) n (N+1) (data s D {X,Y} c ω) := by
  have px : Room.port s ω D {X,Y} (base X) := .inl ⟨hx,by simp [base],rfl,rfl⟩
  have py : Room.port s ω D {X,Y} (base Y) := .inl ⟨hy,by simp [base],rfl,rfl⟩
  obtain ⟨P,hp⟩ := px.start c
  obtain ⟨Q,hq⟩ := py.start c
  right
  refine ⟨F,k,?_⟩
  intro u hu
  obtain ⟨ht,G,hg,out,t⟩ := h _ hu
  obtain ⟨_,_,_,ch,v⟩ := t.relay j.net (area_partition D c) hp.thread hq.thread hg.thread
    Xr Yr (fun k => e.1 (j.inner (hp.end_eq ▸ k))) (fun k => out (j.outer k))
    (fun k => e.2 (j.outer (hq.end_eq ▸ k))) (j.hidden hp) (j.hidden hq) (j.hidden hg)
  exact use_relay hp hq ne hg ht ch v l


end Account
end Room
end Trace
end Toth
