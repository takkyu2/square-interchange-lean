module

public import Toth.WallPrice

/-! Recovering the entire ledger after a local transposition of two destinations. -/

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

abbrev Log := Finset (Point × Point)

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}

def keys (R : Log) := R.image Prod.fst

def data (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) (ω : Sample) :=
  ledger s ω D C c

def value (R : Log) (p : Point) :=
  if h : ∃ q, (p,q) ∈ R then h.choose else p

def mapOf (D : Finset Site) (C : Set Site) (R : Log) (p : Point) :=
  toNext D C (value R p)

def turn (x y : Point) (R : Log) :=
  R.image fun z => (Equiv.swap x y z.1,z.2)

def Realized (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) (R : Log) :=
  ∃ ω, data s D C c ω = R

theorem data_meas (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) :
    Measurable (data s D C c) :=
  measurable_to_countable' fun _ => (measurable_ledger_eq ..).setOf

theorem keys_mem : p ∈ keys R ↔ ∃ q, (p,q) ∈ R := by
  simp [keys]

theorem turn_mem : (p,q) ∈ turn x y R ↔ (Equiv.swap x y p,q) ∈ R := by
  rw [turn,Finset.mem_image]
  refine ⟨?_,fun h => ⟨_,h,Prod.ext (Equiv.swap_apply_self _ _ _) rfl⟩⟩
  rintro ⟨⟨a,b⟩,k,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  simpa only [Equiv.swap_apply_self] using k

theorem keys_turn (hx : x ∈ keys R) (hy : y ∈ keys R) : keys (turn x y R) = keys R := by
  ext p
  rw [keys_mem]
  simp only [turn_mem,← keys_mem]
  by_cases k : p = x
  · simp [k,hx,hy]
  by_cases l : p = y
  · simp [l,hx,hy]
  rw [Equiv.swap_apply_of_ne_of_ne k l]

theorem read_map (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (c : Site → I) :
    mapOf D C (data s D C c ω) = Room.routes s ω D C c := by
  funext p
  rw [ledger_read]
  unfold mapOf value data
  split <;> rfl

theorem data_mem : (p,q) ∈ data s D C c ω ↔
    feed s ω D C c p ∧ dest s ω (zone D c p) C p = q := by
  rw [data,ledger_mem]
  exact and_congr_right fun h => (port.end_iff h).symm

theorem source_mem : p ∈ keys (data s D C c ω) ↔ feed s ω D C c p :=
  keys_mem.trans (by simp only [data_mem];exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩)

theorem Realized.use (h : Realized s D C c R) (e : p ∈ keys R) : p.1 ∈ D := by
  obtain ⟨ω,rfl⟩ := h
  exact (source_mem.mp e).mem

theorem Realized.single (h : Realized s D C c R) {u : Point}
    (k : (p,q) ∈ R) (l : (p,u) ∈ R) : q = u := by
  obtain ⟨ω,rfl⟩ := h
  exact (data_mem.mp k).2.symm.trans (data_mem.mp l).2

theorem Realized.content (h : Realized s D C c R) (k : (p,q) ∈ R) : value R p = q := by
  have e : ∃ q, (p,q) ∈ R := ⟨_,k⟩
  rw [value,dite_eq_left e]
  exact h.single e.choose_spec k

def unpack : Point ⊕ Point → Point := Sum.elim id id

theorem recover_log (h : Realized s D C c R) (k : Realized s D C c T)
    (a : keys R = keys T) (b : mapOf D C R = mapOf D C T) : R = T := by
  have v (p : Point) : value R p = value T p := by
    have inv (u : Point) : unpack (toNext D C u) = u := by unfold toNext;split <;> rfl
    rw [← inv (value R p),← inv (value T p)]
    exact congrArg unpack (congrFun b _)
  ext ⟨p,q⟩
  constructor
  · intro hp
    obtain ⟨u,hu⟩ := keys_mem.mp (show p ∈ keys T by rw [← a];exact keys_mem.mpr ⟨_,hp⟩)
    exact ((k.content hu).symm.trans ((v p).symm.trans (h.content hp))) ▸ hu
  intro hp
  obtain ⟨u,hu⟩ := keys_mem.mp (show p ∈ keys R by rw [a];exact keys_mem.mpr ⟨_,hp⟩)
  exact ((h.content hu).symm.trans ((v p).trans (k.content hp))) ▸ hu


theorem Realized.turned (h : Realized s D C c R) (x y : Point) (p : Point) :
    value (turn x y R) p = value R (Equiv.swap x y p) ∨
      p ∉ keys (turn x y R) := by
  by_cases k : p ∈ keys (turn x y R)
  · left
    have e := keys_mem.mp k
    rw [value,dite_eq_left e]
    exact (h.content (turn_mem.mp e.choose_spec)).symm
  exact .inr k

theorem Realized.swaps (h : Realized s D C c R) (hx : x ∈ keys R) (hy : y ∈ keys R)
    (d : x ≠ y) (e : unit c x = unit c y) :
    Switch (unit c) x y (mapOf D C R) (mapOf D C (turn x y R)) := by
  have v (p : Point) : value (turn x y R) p = value R (Equiv.swap x y p) := by
    rcases h.turned x y p with t|t
    · exact t
    have u := t
    rw [keys_turn hx hy] at u
    have a : p ≠ x := fun l => u (l.symm ▸ hx)
    have b : p ≠ y := fun l => u (l.symm ▸ hy)
    simp only [keys_mem] at t u
    rw [Equiv.swap_apply_of_ne_of_ne a b,value,value,dite_eq_right u,dite_eq_right t]
  refine ⟨d,e,?_,?_,?_⟩
  · rw [mapOf,v,Equiv.swap_apply_left];rfl
  · rw [mapOf,v,Equiv.swap_apply_right];rfl
  intro z a b
  rw [mapOf,v,Equiv.swap_apply_of_ne_of_ne a b];rfl

theorem local_book (s : ℝ) (A : Finset Site) (C : Set Site) :
    OnEdges (incident A) (fun ω => book s ω A C) :=
  fun _ _ h => agrees (fun i _ => word_congr (h i)) _

theorem incident_mono (k : A ⊆ D) : incident A ⊆ incident D := by
  intro e he
  obtain ⟨a,h,u⟩ := incident_mem.mp he
  exact incident_mem.mpr ⟨_,k h,u⟩

theorem location (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I) :
    OnEdges (incident D) (data s D C c) := by
  intro ω ζ e
  unfold data ledger
  exact Finset.biUnion_congr rfl fun j _ => local_book s (area D c j) C _ _ (fun i a k =>
    e i a (incident_mono (Finset.filter_subset ..) k))

theorem book_eq {u : Finset Site} (h : Disjoint u A) (s : ℝ) (C : Set Site) (ω ζ : Sample) :
    book s (replace (core A) ω ζ) u C = book s ω u C := by
  apply local_book
  intro i e he
  obtain ⟨a,l,m⟩ := incident_mem.mp he
  have k : e ∉ core A := by
    intro t
    apply Finset.disjoint_left.mp h l
    exact m.elim (fun r => r.symm ▸ (core_iff.mp t).1)
      (fun r => r.symm ▸ (core_iff.mp t).2)
  simp [replace,k]

theorem book_at : (p,q) ∈ book s ω (zone D c p) C ↔ (p,q) ∈ data s D C c ω := by
  rw [book_mem,data,ledger_mem];rfl

theorem book_mem_at (h : p.1 ∈ zone D c x) :
    (p,q) ∈ book s ω (zone D c x) C ↔ (p,q) ∈ data s D C c ω := by
  rw [← book_at,zone_eq h]



theorem outside (k : p.1 ∉ zone D c x) (s : ℝ) (C : Set Site) (ω ζ : Sample) :
    (p,q) ∈ data s D C c (replace (core (zone D c x)) ω ζ) ↔ (p,q) ∈ data s D C c ω := by
  by_cases h : p.1 ∈ D
  · have d : Disjoint (zone D c p) (zone D c x) :=
      Finset.disjoint_left.mpr fun _ a b => zone_away h k b a
    rw [← book_at,← book_at,book_eq d]
  exact iff_of_false (fun e => h (data_mem.mp e).1.mem) (fun e => h (data_mem.mp e).1.mem)

theorem local_gate (e : A = zone D c x) (u : unit c p = unit c x)
    (k : p ∈ keys (data s D C c (replace (core A) ω ζ))) :
    p ∈ gates s ω A C := by
  have a : zone D c p = A := (congrArg (area D c) u).trans e.symm
  rw [same_gates A s ω ζ C,mem_gates]
  have h := source_mem.mp k
  unfold feed at h
  rwa [a] at h

theorem local_data (e : A = zone D c x) (k : p ∈ gates s ω A C) :
    (p,q) ∈ data s D C c (replace (core A) ω ζ) ↔
      dest s (replace (core A) ω ζ) A C p = q := by
  have g := mem_gates.mp k
  have a : p.1 ∈ zone D c x := e ▸ g.inside
  have h : zone D c p = A := (zone_eq a).trans e.symm
  rw [data_mem,feed,h,and_iff_right (mem_gates.mp ((same_gates A s ω ζ C).le k))]

theorem not_gate (e : A = zone D c x) (k : p ∉ gates s ω A C) (a : p.1 ∈ A) :
    (p,q) ∉ data s D C c (replace (core A) ω ζ) :=
  fun l => k (local_gate e (in_zone.mp (e ▸ a)).2 (keys_mem.mpr ⟨_,l⟩))

theorem data_reports (e : A = zone D c x)
    (v : data s D C c (replace (core A) ω ζ) = data s D C c (replace (core A) ω ξ)) :
    reports s A ω C (dest s (replace (core A) ω ξ) A C) ζ := by
  intro p hp
  rw [← local_data e hp,v,local_data e hp]

theorem reports_data (e : A = zone D c x) (a : x ∈ gates s ω A C) (b : y ∈ gates s ω A C)
    (r : reports s A ω C (dest s (replace (core A) ω ξ) A C ∘ Equiv.swap x y) ζ) :
    data s D C c (replace (core A) ω ζ) = turn x y (data s D C c (replace (core A) ω ξ)) := by
  ext ⟨p,q⟩
  rw [turn_mem]
  by_cases k : p ∈ gates s ω A C
  · rw [local_data e k,local_data e (Panel.swap_mem a b k),r p k]
    rfl
  rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl;exact k a) (by rintro rfl;exact k b)]
  by_cases l : p.1 ∈ A
  · exact iff_of_false (not_gate e k l) (not_gate e k l)
  subst A
  rw [outside l,outside l]



theorem one_room (e : A = zone D c x) (h : Priced s A ω C d K) (a : Fair s ω A)
    (hx : x ∈ keys R) (hy : y ∈ keys R) (t : unit c x = unit c y) :
    law s {ζ | data s D C c (replace (core A) ω ζ) = R} ≤
      K^2 * law s {ζ | data s D C c (replace (core A) ω ζ) = turn x y R} := by
  by_cases g : ∃ ζ, data s D C c (replace (core A) ω ζ) = R
  · obtain ⟨ξ,rfl⟩ := g
    have ax := local_gate e rfl hx
    have ay := local_gate e t.symm hy
    refine (measure_mono (fun _ v => data_reports e v)).trans
      ((h.bound a ax ay _).trans (mul_le_mul_of_nonneg_left ?_ bot_le))
    exact measure_mono fun _ m => reports_data e ax ay m
  push Not at g
  simp [g]


end Account
end Room
end Trace
end Toth
