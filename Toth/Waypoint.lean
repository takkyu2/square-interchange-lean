module

public import Toth.PassBy
public import Toth.Writing

/-! A transit immediately after a prescribed entrance can be read on the physical trajectory. -/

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

variable {w : Code A} {u : List (core A)} {x : Site} {l : List Pin}

theorem needle_still (u : List (core A)) (p : Point) :
    runWord (needle A) u (.inr p) = .inr p := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    unfold runWord at *
    simpa [Panel.play,needle,Equiv.swap_apply_def]

theorem before_anchor (a : anchor p = some g) (h : g ∉ l) (w : Code A) (C : Set Site) :
    play (notes w l) (switch A C (.inr p)) = .inr p := by
  have h₀ : switch A C (.inr p) = .inr p :=
    missed (show none ≠ anchor p by rw [a];simp)
  rw [h₀,notes,play_append,Equiv.trans_apply]
  change play (l.flatMap (after w)) (runWord (needle A) (w none) (.inr p)) = _
  rw [needle_still,← play_after w C]
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [List.map_cons,chain,Equiv.trans_apply,missed (by rw [a];simp [Ne.symm h.1]),
      Equiv.trans_apply,needle_still,ih h.2]

theorem play_one (g : Pin) (A : Finset Site) (v : List (Station × Station)) :
    play (gate A g.1 g.2 :: v) = (ring A g.1 g.2).trans (play v) := by
  unfold ring
  cases gate A g.1 g.2
  simp only [Panel.play]
  ext
  simp [Equiv.swap_apply_def];split_ifs <;> rfl

theorem Applied.visits (a : Applied s A C ω ξ w) (m : p ∈ gates s ω A C)
    (t : u <+: w (anchor p)) (l : runWord (needle A) u (.inl p.1) = .inl x) :
    Visits s ξ A C p x := by
  have h : port s ξ A C p := mem_gates.mp (a.1.le m)
  obtain ⟨e,v⟩ := pressed m
  cases eq : anchor p with
  | none =>
    rw [eq] at t v
    apply h.visits (u := u.map (needle A))
    · rw [a.2,notes]
      exact (t.map _).trans (List.prefix_append ..)
    rw [show switch A C (.inr p) = .inl p.1 from v]
    exact l
  | some g =>
    rw [eq] at e t v
    have i : g ∈ timeline A ω (pieces s) := by simpa [schedule] using e
    obtain ⟨j,k,u'⟩ := List.append_of_mem i
    have gone : g ∉ j := by
      have h' := order A ω (pieces s)
      rw [u',List.nodup_append] at h'
      exact fun e => h'.2.2 g e g (.head _) rfl
    apply h.visits (u := notes w j ++ gate A g.1 g.2 :: u.map (needle A))
    · obtain ⟨r,d⟩ := t
      rw [a.2,u',notes,notes,List.flatMap_append,List.flatMap_cons,after,← d]
      exact ⟨(r.map (needle A)) ++ k.flatMap (after w),by simp⟩
    rw [play_append,Equiv.trans_apply,before_anchor eq gone,play_one,Equiv.trans_apply,
      show ring A g.1 g.2 (.inr p) = .inl p.1 from v]
    exact l

end Cue
end Room
end Trace
end Toth
