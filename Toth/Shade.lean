module

public import Toth.Lacing

/-! Freeze a larger boundary. Its time gaps encode every interior clock relevant to the smaller tile. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Cue

open Slots Slots.Cuts

variable {s : ℝ} {ω ξ : Sample} {A : Finset Site} {C : Set Site}
  {i n : ℕ} {p q : Point} {g : Pin} {t : Tick} {j : Option Pin}
open Named
variable {B M : Finset Site} {ζ η : Sample} {H : Finset Edge}

abbrev summary (s : ℝ) (M : Finset Site) (ω ζ : Sample) :=
  file (core M) (windows s M ω) ζ

theorem letters_eq (z : Row s M ω) (ζ : Sample) :
    letters z ζ = sounds z ++ ((summary s M ω ζ z.1).2 z.2) := by
  rw [letters,packet,sounds]
  apply congrArg (List.append _)
  change _ = portion _ _ _
  have k := fixed_inside M ω ζ z.1
  unfold portion
  rw [← word_congr k]
  apply List.filter_congr
  intro t m
  rw [k.time m];rfl

def flag (H : Finset Edge) (t : Tick) := decide (t.1 ∈ H)

theorem filtered (a : Distinct ω) (b : Distinct (replace (core M) ω ζ))
    (sub : H ⊆ incident M) (i : Block s) :
    word H (replace (core M) ω ζ i) =
      (List.finRange _).flatMap fun j : Rows s M ω i => (letters ⟨i,j⟩ ζ).filter (flag H) := by
  have t := packet_word (fixed_wall M ω ζ i) (a _) (b _) (apart _)
  rw [parts] at t
  rw [← filter_word sub,← t,List.filter_flatMap]
  rfl

theorem row_selection (a : Distinct ω) (b : Distinct (replace (core M) ω ζ))
    (sub : incident A ⊆ core M) (i : Block s) :
    select A (weave (summary s M ω ζ) (rowList s M ω i)) =
      (word (incident A) (replace (core M) ω ζ i)).map (Prod.mk i.val) := by
  have t : incident A ⊆ incident M := sub.trans (Finset.filter_subset ..)
  rw [filtered a b t,select,weave,rowList,List.flatMap_map,List.filter_flatMap,List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  rw [line,List.filter_map,letters_eq,List.filter_append]
  have k : (sounds (Sigma.mk (β := Rows s M ω) i j)).filter (flag (incident A)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t m e
    exact Finset.disjoint_left.mp (apart M) (mem_word.mp (portion_mem.mp m).1).1
      (sub (of_decide_eq_true e))
  rw [k,List.nil_append]
  rfl

theorem projection (a : Distinct ω) (b : Distinct (replace (core M) ω ζ))
    (sub : incident A ⊆ core M) (n) (hn : n ≤ pieces s) :
    select A (weave (summary s M ω ζ) (rowUp s M ω n hn)) =
      timeline A (replace (core M) ω ζ) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [timeline,rowUp,weave,List.flatMap_append,select,List.filter_append]
    exact congrArg₂ List.append (ih _) (row_selection a b sub _)

theorem Aside.word_eq (a : Distinct ω) (b : Distinct (replace (core M) ω ζ))
    (c : Distinct (replace (core M) ω η)) (sub : H ⊆ incident M) (d : Disjoint H (core A))
    (e : Aside A (summary s M ω ζ) (summary s M ω η)) (i : Block s) :
    word H (replace (core M) ω η i) = word H (replace (core M) ω ζ i) := by
  rw [filtered a b sub,filtered a c sub]
  apply List.flatMap_congr
  intro j _
  rw [letters_eq,letters_eq,List.filter_append,List.filter_append]
  exact congrArg (List.append _) (e.2 (flag H) (fun t m => decide_eq_false
    (Finset.disjoint_right.mp d m)) i j)

theorem Aside.at_site (a : Distinct ω) (b : Distinct (replace (core M) ω ζ))
    (c : Distinct (replace (core M) ω η))
    (e : Aside A (summary s M ω ζ) (summary s M ω η)) (x : Site) (hx : x ∉ A)
    (i : Block s) :
    word (incident {x}) (replace (core M) ω η i) =
      word (incident {x}) (replace (core M) ω ζ i) := by
  by_cases k : x ∈ M
  · apply e.word_eq a b c
    · intro f h
      obtain ⟨u,v,w⟩ := incident_mem.mp h
      rw [Finset.mem_singleton.mp v] at w
      exact incident_mem.mpr ⟨x,k,w⟩
    refine Finset.disjoint_left.mpr fun f hf hc => hx ?_
    obtain ⟨u,v,w⟩ := incident_mem.mp hf
    rw [Finset.mem_singleton.mp v] at w
    rcases w with rfl|rfl
    · exact (core_iff.mp hc).1
    exact (core_iff.mp hc).2
  apply word_congr
  intro f hf
  obtain ⟨u,v,w⟩ := incident_mem.mp hf
  rw [Finset.mem_singleton.mp v] at w
  have t : f ∉ core M := by
    intro l
    apply k
    rcases w with rfl|rfl
    · exact (core_iff.mp l).1
    exact (core_iff.mp l).2
  simp [replace,t]

end Cue
end Room
end Trace
end Toth
