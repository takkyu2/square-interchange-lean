module

public import Toth.Dilute

/-! Transfer a realization between two arrangements of the wall times. Only the ordering of named wall events is retained. -/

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

namespace Renewal

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}


open Function
structure SameWall (s : ℝ) (A : Finset Site) (ω ξ : Sample) : Prop where
  roster : ∀ i < pieces s, ticks (walls A) (ω i) = ticks (walls A) (ξ i)
  times : ∀ i < pieces s, ∀ t ∈ ticks (walls A) (ω i), ∀ u ∈ ticks (walls A) (ω i),
    Slots.time (ω i) t ≤ Slots.time (ω i) u ↔ Slots.time (ξ i) t ≤ Slots.time (ξ i) u

variable (h : SameWall s A ω ξ)

include h in
theorem SameWall.gates_same (C : Set Site) : gates s ω A C = gates s ξ A C := by
  ext p
  simp only [mem_gates,port]
  refine or_congr Iff.rfl (exists_congr fun i => exists_congr fun t =>
    and_congr_right fun j => ?_)
  by_cases g : door A t.1
  · have v := h.roster i j
    have k : t ∈ ticks (walls A) (ω i) ↔ t ∈ ticks (walls A) (ξ i) := by rw [v]
    simp only [mem_ticks,walls_iff,g,true_and] at k
    simp only [Trace.occurs,k]
  simp [g]

def SameWall.index (h : SameWall s A ω ξ) (v : Row s A ξ) : Row s A ω := ⟨v.1,
  Fin.cast (by rw [h.roster _ (Finset.mem_range.mp v.1.property)]) v.2⟩

include h in
theorem SameWall.row_agree (a : Distinct ω) (b : Distinct ξ) (j : Row s A ξ) : sounds (h.index j) = sounds j := by
  let L := j.1.val
  let G := walls A
  have r := Finset.mem_range.mp j.1.property
  have u : ticks G (ω L) = ticks G (ξ L) := h.roster _ r
  have m (t : Tick) : t ∈ sounds (h.index j) ↔ t ∈ sounds j := by
    rw [sounds,sounds,portion_mem,portion_mem,mem_word,mem_word,
      ← mem_ticks,← mem_ticks]
    change t ∈ ticks G (ω L) ∧ _ ↔ t ∈ ticks G (ξ L) ∧ _
    rw [← u]
    refine and_congr_right fun g => ?_
    have k : preceding G (ω L) (Slots.time (ω L) t) =
        preceding G (ξ L) (Slots.time (ξ L) t) := by
      ext x
      rw [preceding,preceding,Finset.mem_filter,Finset.mem_filter,← u]
      exact and_congr_right fun l => h.times _ r _ l _ g
    change number G (ω L) _ = _ ↔ number G (ξ L) _ = _
    refine (Fin.ext_iff.trans ?_).trans Fin.ext_iff.symm
    change (preceding G (ω L) (Slots.time (ω L) t)).card = j.2.val ↔
      (preceding G (ξ L) (Slots.time (ξ L) t)).card = j.2.val
    rw [k]
  by_cases p : ∃ t, t ∈ sounds j
  · obtain ⟨t,z⟩ := p
    have f (χ : Sample) (d : Distinct χ) (v : Row s A χ) (e : t ∈ sounds v) :
        sounds v = [t] := by
      obtain ⟨n,q⟩ := portion_mem.mp e
      change number (walls A) (χ v.1) (Slots.time (χ v.1) t) = v.2 at q
      unfold sounds windows
      simpa only [q] using sole n (d _)
    rw [f _ a _ ((m _).mpr z),f _ b _ z]
  simp only [not_exists] at p
  rw [List.eq_nil_iff_forall_not_mem.mpr (fun t => mt (m t).mp (p t)),
    List.eq_nil_iff_forall_not_mem.mpr p]

theorem fin_list {n m : ℕ} (e : n = m) :
    (List.finRange n).map (Fin.cast e) = List.finRange m := by subst m;simp

include h in
theorem SameWall.rows_agree :
    (rows s A ξ).map h.index = rows s A ω := by
  have l (i : Block s) : (rowList s A ξ i).map h.index = rowList s A ω i := by
    have t : (ticks (walls A) (ξ i)).card + 1 = (ticks (walls A) (ω i)).card + 1 := by
      rw [h.roster _ (Finset.mem_range.mp i.property)]
    rw [rowList,rowList,← fin_list t,List.map_map,List.map_map]
    rfl
  suffices ∀ n (p : n ≤ pieces s), (rowUp s A ξ n p).map h.index = rowUp s A ω n p from
    this _ le_rfl
  intro n
  induction n with
  | zero => intro;simp [rowUp]
  | succ n ih => intro p;rw [rowUp,rowUp,List.map_append,l,ih]

include h in
theorem SameWall.pulse_agree (a : Distinct ω) (b : Distinct ξ)
    (C : Set Site) (j : Row s A ξ) : pulse C (h.index j) = pulse C j := by
  have eq : early (h.index j) ↔ early j := by
    simp only [early,index]
    refine and_congr Iff.rfl ⟨fun k => Fin.ext ?_,fun k => Fin.ext ?_⟩
    · have z := congrArg Fin.val k;exact z
    · have z := congrArg Fin.val k;exact z
  rw [pulse,pulse,chime,chime,h.row_agree a b,eq]
  rfl

include h in
theorem SameWall.station (a : Distinct ω) (b : Distinct ξ) (C : Set Site)
    (w : Row s A ω → List (core A)) :
    chain (needle A) (pulse C) (w ∘ h.index) (rows s A ξ) =
      chain (needle A) (pulse C) w (rows s A ω) := by
  rw [← h.rows_agree]
  generalize rows s A ξ = L
  induction L with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons,chain,chain,h.pulse_agree a b,ih]
    rfl


theorem desk_eq {P : Finset Point} {f : Equiv.Perm (Deck A P)}
    (a : Executes (period s ω A C) f) (b : Executes (period s ξ A C) f)
    (e : gates s ω A C = P) (v : gates s ξ A C = P) :
    book s ω A C = book s ξ A C := by
  rw [book,book,e,v]
  apply Finset.image_congr
  intro p l
  have g (p) : p ∈ P ↔ port s ω A C p := by rw [← e,mem_gates]
  have k (p) : p ∈ P ↔ port s ξ A C p := by rw [← v,mem_gates]
  let x : P := ⟨p,l⟩
  let y : P := ⟨_,(g _).mpr ((g _).mp l).destination.1⟩
  have q : dest s ω A C p = mirror y.val := (mirror_mirror _).symm
  exact Prod.ext rfl (q.trans ((dest_realized b k x y).mp
    ((dest_realized a g x y).mpr q)).symm)

theorem compactWords (x : Short A d) (s : ℝ) (C : Set Site) (ξ : Sample)
    (w : Row s A ξ → List (core A)) :
    ∃ v : Row s A ξ → List (core A),
      (∀ j, (v j).length ≤ 2*d*Fintype.card (Board s A ξ C)) ∧
      chain (contact A (gates s ξ A C)) (release C) v (rows s A ξ) =
        chain (contact A (gates s ξ A C)) (release C) w (rows s A ξ) := by
  choose v l e using fun j => (x.net (gates s ξ A C)).compress (w j)
  refine ⟨v,l,?_⟩
  generalize rows s A ξ = L
  induction L with
  | nil => rfl
  | cons j r ih => rw [chain,chain,e,ih]

include h in
theorem SameWall.finite (a : Distinct ω) (b : Fair s ξ A)
    (r : Short A d) (C : Set Site) :
    ∃ v : Row s A ξ → List (core A),
      (∀ j, (v j).length ≤ 2*d*Fintype.card (Board s A ξ C)) ∧
      law s {ζ | reading (windows s A ξ) (core A) ζ = v} ≤ law s (matchesAt s C A ω ξ) := by
  have k : replace (core A) ω ω = ω := by funext i e;simp [replace]
  have g : chain (needle A) (pulse C) (inside s A ω ω) (rows s A ω) = period s ω A C :=
    (pulse_all (s := s) (A := A) (ζ := ω) a (by rwa [k]) C).trans (by rw [k])
  obtain ⟨v,l,p⟩ := compactWords r s C ξ (inside s A ω ω ∘ h.index)
  refine ⟨v,l,measure_mono_ae ?_⟩
  filter_upwards [b.2] with ζ t
  intro e
  change inside s A ξ ζ = v at e
  have f := actual b.1 t C s
  rw [e,p] at f
  have q := release_chain C (inside s A ω ω ∘ h.index) (rows s A ξ)
  rw [h.station a b.1,g] at q
  exact desk_eq f q (same_gates A s ξ ζ C).symm (h.gates_same C)

end Renewal
end Account
end Room
end Trace
end Toth
