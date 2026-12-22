module

public import Toth.Gaps
public import Toth.Offers

/-! Interleaving fresh internal words and frozen boundary rings. A time-zero cut precedes the first gap. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

open Slots Slots.Cuts

variable {A : Finset Site} {e : Edge} {s : ℝ} {ω ζ : Sample} {C : Set Site}

def walls (A : Finset Site) := (incident A).filter (door A)
def core (A : Finset Site) := (incident A).filter fun e => ¬door A e

theorem parts (A : Finset Site) : walls A ∪ core A = incident A :=
  Finset.filter_union_filter_not_eq _ _

theorem apart (A : Finset Site) : Disjoint (walls A) (core A) :=
  Finset.disjoint_left.mpr fun _ l k => (Finset.mem_filter.mp k).2 (Finset.mem_filter.mp l).2

theorem walls_iff : e ∈ walls A ↔ door A e := by
  refine ⟨fun m => (Finset.mem_filter.mp m).2,fun h => Finset.mem_filter.mpr
    ⟨incident_mem.mpr ⟨_,h.2,?_⟩,h⟩⟩
  unfold adjacent dst
  split <;> simp

theorem core_iff : e ∈ core A ↔ e.1 ∈ A ∧ tip e ∈ A := by
  rw [core,Finset.mem_filter,incident_mem]
  simp only [adjacent,door,src,dst,Finset.mem_coe]
  by_cases a : e.1 ∈ A <;> by_cases b : tip e ∈ A <;> simp [a,b] <;> grind

theorem fixed_wall (A : Finset Site) (ω ζ : Sample) (i : ℕ) :
    Fixed (walls A) (ω i) (replace (core A) ω ζ i) := by
  intro e h
  have k := Finset.disjoint_left.mp (apart A) h
  simp [replace,k]

theorem fixed_inside (A : Finset Site) (ω ζ : Sample) (i : ℕ) :
    Fixed (core A) (ζ i) (replace (core A) ω ζ i) := by
  intro e h
  simp [replace,h]

abbrev Rows (s : ℝ) (A : Finset Site) (ω : Sample) (i : Block s) := Gap (walls A) (ω i)
abbrev Row (s : ℝ) (A : Finset Site) (ω : Sample) := Sigma (Rows s A ω)

def windows (s : ℝ) (A : Finset Site) (ω : Sample) (i : Block s) :=
  Slots.Cuts.region (walls A) (ω i)

theorem divisions (s : ℝ) (A : Finset Site) (ω : Sample) : Division (windows s A ω) :=
  ⟨fun _ _ => region_meas ..,fun _ => regions_disjoint ..,fun _ _ => ⟨_,rfl⟩⟩

def rowList (s : ℝ) (A : Finset Site) (ω : Sample) (i : Block s) : List (Row s A ω) :=
  (List.finRange _).map (Sigma.mk i)

theorem in_row (i : Block s) (j : Row s A ω) :
    j ∈ rowList s A ω i ↔ j.1 = i := by
  rcases j with ⟨k,b⟩
  simp only [rowList,List.mem_map,List.mem_finRange,true_and]
  exact ⟨by rintro ⟨_,e⟩;exact (Sigma.mk.inj e).1.symm,by rintro rfl;exact ⟨_,rfl⟩⟩

def rowUp (s : ℝ) (A : Finset Site) (ω : Sample) : (n : ℕ) → n ≤ pieces s → List (Row s A ω)
  | 0, _ => []
  | n+1,h => rowUp s A ω n (by omega) ++ rowList s A ω ⟨n,Finset.mem_range.mpr h⟩

def rows (s : ℝ) (A : Finset Site) (ω : Sample) := rowUp s A ω (pieces s) le_rfl

theorem mem_up (n) (hn : n ≤ pieces s) (j : Row s A ω) :
    j ∈ rowUp s A ω n hn ↔ j.1.val < n := by
  induction n with
  | zero => simp [rowUp]
  | succ n ih =>
    rw [rowUp,List.mem_append,ih,in_row,Subtype.ext_iff]
    dsimp only
    omega

theorem in_rows (j : Row s A ω) : j ∈ rows s A ω :=
  (mem_up _ _ _).mpr (Finset.mem_range.mp j.1.property)

theorem up_nodup (s : ℝ) (A : Finset Site) (ω : Sample) (n) (hn : n ≤ pieces s) :
    (rowUp s A ω n hn).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [rowUp,List.nodup_append]
    refine ⟨ih _,(List.nodup_finRange _).map (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2),?_⟩
    rintro a ha b hb rfl
    have h := (mem_up _ _ _).mp ha
    rw [(in_row ..).mp hb] at h
    exact lt_irrefl _ h

def sounds (j : Row s A ω) := portion (windows s A ω j.1 j.2) (walls A) (ω j.1)

def chime (j : Row s A ω) := sweep A j.1.val (sounds j)

def needle (A : Finset Site) (e : core A) : Station × Station :=
  (.inl e.val.1,.inl (tip e.val))

def early (j : Row s A ω) := j.1.val = 0 ∧ j.2 = 0

def pulse (C : Set Site) (j : Row s A ω) : Equiv.Perm Station :=
  if early j then (openCuts A C).trans (chime j) else chime j

theorem early_silent (j : Row s A ω) (h : early j) : chime j = Equiv.refl Station := by
  have e : sounds j = [] := by rw [sounds,h.2];exact start_gap ..
  rw [chime,e]
  rfl


theorem same_gates (A : Finset Site) (s : ℝ) (ω ζ : Sample) (C : Set Site) :
    gates s ω A C = gates s (replace (core A) ω ζ) A C := by
  ext p
  rw [mem_gates,mem_gates,port,port]
  refine or_congr Iff.rfl (exists_congr fun i => exists_congr fun t => ?_)
  by_cases h : door A t.1
  · unfold occurs
    rw [fixed_wall A ω ζ i _ (walls_iff.mpr h)]
  simp [h]

def inside (s : ℝ) (A : Finset Site) (ω ζ : Sample) :=
  reading (windows s A ω) (core A) ζ

def letters (j : Row s A ω) (ζ : Sample) : List Tick :=
  packet (walls A) (core A) (ω j.1) (replace (core A) ω ζ j.1) j.2

theorem interior_word (j : Row s A ω) (ζ : Sample) :
    (inside s A ω ζ j).map (needle A) =
      (portion (windows s A ω j.1 j.2) (core A) (replace (core A) ω ζ j.1)).map
        (gate A j.1) := by
  let D := windows s A ω j.1 j.2
  have k := fixed_inside A ω ζ j.1
  have h : portion D (core A) (ζ j.1) = portion D (core A) (replace (core A) ω ζ j.1) := by
    unfold portion
    rw [← word_congr k]
    apply List.filter_congr
    intro t h
    rw [k.time h]
  let f := fun e : Edge => ((Sum.inl e.1 : Station),(Sum.inl (tip e) : Station))
  have e : needle A = f ∘ Subtype.val := rfl
  rw [e,← List.map_map,inside,reading,observe_val,h,List.map_map]
  apply List.map_congr_left
  intro t ht
  have q := (Finset.mem_filter.mp (mem_word.mp (portion_mem.mp ht).1).1).2
  rw [gate,ite_eq_right q];rfl

theorem chime_word (j : Row s A ω) (ζ : Sample) :
    (chime j).trans (runWord (needle A) (inside s A ω ζ j)) =
      sweep A j.1 (letters j ζ) := by
  rw [runWord,interior_word,chime,sweep,sweep,letters,packet,List.map_append,play_append]
  rfl



theorem chime_many (ζ : Sample) (i : Block s) (L : List (Rows s A ω i)) :
    chain (needle A) chime (inside s A ω ζ) (L.map (Sigma.mk i)) =
      sweep A i (L.flatMap fun j => letters (s := s) (A := A) (ω := ω) ⟨i,j⟩ ζ) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.map_cons,chain,← Equiv.trans_assoc,chime_word,ih,List.flatMap_cons,sweep,sweep,
      sweep,List.map_append,play_append]

def Distinct (ω : Sample) := ∀ i, Injective (time (ω i))

theorem chime_slab (a : Distinct ω) (b : Distinct (replace (core A) ω ζ)) (i : Block s) :
    chain (needle A) chime (inside s A ω ζ) (rowList s A ω i) =
      sweep A i (word (incident A) (replace (core A) ω ζ i)) := by
  rw [rowList,chime_many]
  have t := packet_word (fixed_wall A ω ζ i) (a _) (b _) (apart _)
  rw [parts] at t
  exact congrArg (sweep A i) t

theorem chime_up (a : Distinct ω) (b : Distinct (replace (core A) ω ζ)) (n) (hn : n ≤ pieces s) :
    chain (needle A) chime (inside s A ω ζ) (rowUp s A ω n hn) =
      play (hours (replace (core A) ω ζ) A n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowUp,chain_add,ih,chime_slab a b,hours,play_append]
    rfl

def first (s : ℝ) (A : Finset Site) (ω : Sample) : Row s A ω :=
  ⟨⟨0,Finset.mem_range.mpr (by unfold pieces;omega)⟩,0⟩

theorem early_iff (j : Row s A ω) : early j ↔ j = first s A ω := by
  rcases j with ⟨⟨i,hi⟩,j⟩
  change (i = 0 ∧ j = 0) ↔ _
  constructor
  · rintro ⟨rfl,rfl⟩
    rfl
  rintro h
  obtain ⟨e,q⟩ := Sigma.mk.inj h
  have t : i = 0 := congrArg Subtype.val e
  subst i
  exact ⟨rfl,eq_of_heq q⟩

theorem up_starts (s : ℝ) (A : Finset Site) (ω : Sample) {n} (h : 0 < n) (hn : n ≤ pieces s) :
    ∃ l, rowUp s A ω n hn = first s A ω :: l := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rowUp]
    by_cases e : 0 < n
    · obtain ⟨l,g⟩ := ih e (by omega)
      rw [g]
      exact ⟨_,rfl⟩
    have k : n = 0 := by omega
    subst n
    rw [rowUp,List.nil_append,rowList,List.finRange_succ,List.map_cons]
    exact ⟨_,rfl⟩

theorem pulse_all (a : Distinct ω) (b : Distinct (replace (core A) ω ζ)) (C : Set Site) :
    chain (needle A) (pulse C) (inside s A ω ζ) (rows s A ω) =
      period s (replace (core A) ω ζ) A C := by
  have eq (L : List (Row s A ω)) (h : first s A ω ∉ L) :
      chain (needle A) (pulse C) (inside s A ω ζ) L =
        chain (needle A) chime (inside s A ω ζ) L := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      simp only [List.mem_cons,not_or] at h
      rw [chain,chain,ih h.2,pulse,ite_eq_right (mt (early_iff _).mp (Ne.symm h.1))]
  rw [rows,period,← chime_up a b _ le_rfl]
  have g := up_nodup s A ω _ le_rfl
  obtain ⟨l,t⟩ := up_starts s A ω (by unfold pieces;omega) (le_refl (pieces s))
  rw [t] at g ⊢
  rw [chain,chain,eq l (List.nodup_cons.mp g).1,pulse,ite_eq_left ((early_iff _).mpr rfl)]
  rfl


end Room
end Trace
end Toth
