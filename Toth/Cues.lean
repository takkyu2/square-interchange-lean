module

public import Toth.Fits
public import Toth.WallPrice

/-! An insertion schedule indexed by actual labelled rings and the collective time-zero cut. -/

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

def anchor (p : Point) : Option Pin := p.2.2.map fun t => (p.2.1,t)

def timeline (A : Finset Site) (ω : Sample) : ℕ → List Pin
  | 0 => []
  | i+1 => timeline A ω i ++ (word (incident A) (ω i)).map (Prod.mk i)

def schedule (s : ℝ) (A : Finset Site) (ω : Sample) :=
  none :: (timeline A ω (pieces s)).map some

theorem mark :
    g ∈ timeline A ω n ↔ g.1 < n ∧ g.2 ∈ word (incident A) (ω g.1) := by
  rcases g with ⟨i,t⟩
  induction n with
  | zero => simp [timeline]
  | succ n ih =>
    simp only [timeline,List.mem_append,ih,List.mem_map,Prod.mk.injEq]
    by_cases k : n = i
    · subst i;simp
    simp [k];omega

theorem order (A : Finset Site) (ω : Sample) (n : ℕ) : (timeline A ω n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [timeline,List.nodup_append]
    refine ⟨ih,(nodup_word ..).map (fun _ _ e => (Prod.mk.inj e).2),?_⟩
    rintro a h b hb rfl
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
    exact lt_irrefl _ (mark.mp h).1

theorem unique (s : ℝ) (A : Finset Site) (ω : Sample) :
    (schedule s A ω).Nodup :=
  List.nodup_cons.mpr ⟨by simp,(order ..).map (fun _ _ => Option.some.inj)⟩

theorem member : some g ∈ schedule s A ω ↔
    g.1 < pieces s ∧ g.2.1 ∈ incident A ∧ occurs (ω g.1) g.2 := by
  simp [schedule,mark,occurs]

def action (A : Finset Site) (C : Set Site) : Option Pin → Equiv.Perm Station
  | none => openCuts A C
  | some g => ring A g.1 g.2

theorem action_exists (m : j ∈ schedule s A ω) (C : Set Site) :
    ∃ f : Equiv.Perm (Board s A ω C), Executes (action A C j) f := by
  apply realizes
  intro u
  cases j with
  | none => exact initial_image u
  | some g =>
    obtain ⟨i,e,h⟩ := member.mp m
    by_cases d : door A g.2.1
    · have g' : entry A g ∈ gates s ω A C :=
        mem_gates.mpr (.inr ⟨_,_,i,h,d,rfl⟩)
      rw [action,ring,gate,ite_eq_left d,Equiv.swap_apply_def]
      split
      · exact ⟨.inr ⟨_,g'⟩,rfl⟩
      split
      · exact ⟨.inl ⟨_,d.2⟩,rfl⟩
      exact ⟨u,rfl⟩
    have a := core_iff.mp (show g.2.1 ∈ core A from Finset.mem_filter.mpr ⟨e,d⟩)
    rw [action,ring,gate,ite_eq_right d]
    rw [Equiv.swap_apply_def]
    split
    · exact ⟨.inl ⟨_,a.2⟩,rfl⟩
    split
    · exact ⟨.inl ⟨_,a.1⟩,rfl⟩
    exact ⟨u,rfl⟩

def fire (s : ℝ) (A : Finset Site) (ω : Sample) (C : Set Site) (j : Option Pin) :=
  if h : j ∈ schedule s A ω then (action_exists h C).choose else Equiv.refl (Board s A ω C)

theorem fire_val (h : j ∈ schedule s A ω) (C : Set Site) :
    Executes (action A C j) (fire s A ω C j) := by
  rw [fire,dite_eq_left h]
  exact (action_exists h C).choose_spec

theorem pressed (h : p ∈ gates s ω A C) :
    anchor p ∈ schedule s A ω ∧ action A C (anchor p) (.inr p) = .inl p.1 := by
  rcases mem_gates.mp h with a|⟨i,t,m,b,d,rfl⟩
  · simp only [anchor,a.2.2.2,Option.map_none]
    exact ⟨List.mem_cons_self,ite_eq_left (And.intro a.2.2 (And.intro a.1 a.2.1))⟩
  have t' : t.1 ∈ incident A := (Finset.mem_filter.mp (walls_iff.mpr d)).1
  exact ⟨member.mpr ⟨m,t',b⟩,ring_out d⟩

theorem missed (h : j ≠ anchor p) : action A C j (.inr p) = .inr p := by
  cases j with
  | none =>
    apply ite_eq_right
    intro g
    exact h (by simp [anchor,g.1.2])
  | some v =>
    apply ring_quiet
    intro g
    exact h (by rw [g];rfl)

theorem strikes {p : ↥(gates s ω A C)} :
    Triggers (ribbon s A ω C) (fire s A ω C) (.inr p) (anchor p.val) := by
  obtain ⟨m,a⟩ := pressed p.property
  refine ⟨mem_exits.mpr ⟨_,rfl⟩,?_,?_⟩
  · intro e
    obtain ⟨q,t⟩ := mem_exits.mp e
    have u := fire_val m C (.inr p)
    rw [t] at u
    exact Sum.inr_ne_inl (u.trans a)
  intro j f
  by_cases l : j ∈ schedule s A ω
  · exact val_inj ((fire_val l C (.inr p)).trans (missed f))
  simp [fire,l]

theorem traced (s : ℝ) (A : Finset Site) (ω : Sample) (C : Set Site) :
    Pulses (ribbon s A ω C) (fire s A ω C) (schedule s A ω) := by
  intro x h
  obtain ⟨p,rfl⟩ := mem_exits.mp h
  exact ⟨_,(pressed p.property).1,strikes⟩

end Cue
end Room
end Trace
end Toth
