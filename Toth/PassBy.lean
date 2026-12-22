module

public import Toth.Ports

/-! Every position reached at an internal stage of the clipped first period belongs to the initial trip. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial


variable {s : ℝ} {ω : Sample} {A : Finset Site} {C : Set Site}
  {p q : Point} {i n : ℕ} {r : Option Tick} {w : List Tick} {x y : Site} {t : Tick}
  {u v : List (Station × Station)}

def Visits (s : ℝ) (ω : Sample) (A : Finset Site) (C : Set Site) (p : Point) (y : Site) :=
  p.1 = y ∨ ∃ q, Trip s ω A C p q ∧ free A C q ∧ q.1 = y

theorem Visits.prepend (a : Trip s ω A C p q) (b : free A C q) (h : Visits s ω A C q y) :
    Visits s ω A C p y := by
  rcases h with e|⟨r,c,d,e⟩
  · exact .inr ⟨_,a,b,e⟩
  exact .inr ⟨_,a.append b c,d,e⟩

theorem clipped {v : List Tick} (h : v <+: w) (hi : i < pieces s) (hx : x ∈ A)
    (a : Times A (ω i) w) (after : ∀ t ∈ w, later (ω i) r t)
    (all : ∀ t, available ω (x,i,r) t → t ∈ w)
    (go : sweep A i v (.inl x) = .inl y) :
    Visits s ω A C (x,i,r) y := by
  induction v generalizing w x r with
  | nil => exact .inl (Sum.inl.inj go)
  | cons t v ih =>
    obtain ⟨l,rfl⟩ := h
    rw [sweep_cons,Equiv.trans_apply] at go
    by_cases j : adjacent x t.1
    · have ho := (a.present t (.head _)).2
      have f : first ω (x,i,r) t := by
        refine ⟨⟨j,ho,after t (.head _)⟩,fun u hu => ?_⟩
        rcases List.mem_cons.mp (all _ hu) with rfl|e
        · exact le_refl (key (ω i) u)
        exact (show key (ω i) t ≤ key (ω i) u from
          le_of_not_ge ((List.pairwise_cons.mp a.strict).1 u e))
      have k : Hop s ω (x,i,r) (jump (x,i,r) t) := ⟨hi,.inr ⟨t,f,rfl⟩⟩
      rw [ring_here (U := A) hx j] at go
      split at go
      · rename_i hm
        exact Visits.prepend (.last k) ⟨hm,by simp [timeZero,jump]⟩
          (ih ⟨l,rfl⟩ hm a.rest a.following (a.covers hm) go)
      rw [sweep_quiet (by
        intro u hu e
        have eq : t = u := Option.some.inj (congrArg (fun a : Point => a.2.2) e)
        subst u
        exact (List.pairwise_cons.mp a.strict).1 _ (List.mem_append_left _ hu) le_rfl)] at go
      contradiction
    rw [ring_far j] at go
    exact ih ⟨l,rfl⟩ hx a.rest (fun u hu => after u (.tail _ hu))
      (fun u hu => (List.mem_cons.mp (all _ hu)).resolve_left fun e => j (e ▸ hu.1)) go

theorem clipped_enter {v : List Tick} (h : v <+: w) (hi : i < pieces s)
    (a : Times A (ω i) w) (d : door A t.1)
    (go : sweep A i v (.inr (entry A (i,t))) = .inl y) :
    Visits s ω A C (entry A (i,t)) y := by
  induction v generalizing w with
  | nil => exact (Sum.inr_ne_inl go).elim
  | cons b v ih =>
    obtain ⟨l,rfl⟩ := h
    rw [sweep_cons,Equiv.trans_apply] at go
    by_cases e : t = b
    · subst b
      rw [ring_out d] at go
      exact clipped ⟨l,rfl⟩ hi d.2 a.rest a.following (a.covers d.2) go
    have k : entry A (i,t) ≠ entry A (i,b) := by
      intro q
      exact e (Option.some.inj (congrArg (fun a : Point => a.2.2) q))
    rw [ring_quiet k] at go
    exact ih ⟨l,rfl⟩ a.rest go

theorem inside_hours (pos : 0 < n) (m : u <+: hours ω A n) :
    ∃ i < n, ∃ w, (w <+: word (incident A) (ω i)) ∧ u = hours ω A i ++ w.map (gate A i) := by
  induction n with
  | zero => omega
  | succ i ih =>
    obtain ⟨l,e⟩ := m
    rw [hours] at e
    rcases List.append_eq_append_iff.mp e with ⟨a,k,b⟩|⟨a,k,b⟩
    · by_cases z : i = 0
      · subst i
        simp [hours] at k
        exact ⟨0,by omega,[],List.nil_prefix,k.1⟩
      obtain ⟨j,jl,w,t,v⟩ := ih (by omega) ⟨a,k.symm⟩
      exact ⟨j,by omega,w,t,v⟩
    obtain ⟨w,t,rfl⟩ := List.prefix_map_iff.mp (show a <+:
      (word (incident A) (ω i)).map (gate A i) from ⟨_,b.symm⟩)
    exact ⟨i,by omega,w,t,k⟩

theorem Result.clipped {b : Station} {v : List Tick}
    (h : Result s ω A C p i b) (h₁ : 0 < i) (hi : i < pieces s)
    (k : v <+: word (incident A) (ω i)) (go : sweep A i v b = .inl y) :
    Visits s ω A C p y := by
  cases b with
  | inl x =>
    obtain ⟨hx,t⟩ := h
    rw [ite_eq_left hi] at t
    have f : free A C (x,i,none) := ⟨hx,fun e => (h₁.ne' e.1).elim⟩
    exact Visits.prepend t f (Room.clipped k hi hx (.word A _) (by simp [later])
      (fun _ l => active_mem.mpr (active_here hx l)) go)
  | inr z =>
    have hz : z.2.1 < i := h.1
    rw [sweep_quiet (fun u _ e => hz.ne (congrArg (fun p : Point => p.2.1) e))] at go
    contradiction

theorem port.visits (m : port s ω A C p)
    (h : u <+: hours ω A (pieces s))
    (e : play u (switch A C (.inr p)) = .inl y) : Visits s ω A C p y := by
  obtain ⟨i,hi,v,l,rfl⟩ := inside_hours (show 0 < pieces s by simp [pieces]) h
  rw [play_append,Equiv.trans_apply] at e
  rcases m with ⟨a,b,k⟩|⟨j,t,hj,o,d,rfl⟩
  · rw [switch,ite_eq_left (show timeZero p ∧ p.1 ∈ (A : Set Site) ∩ C from ⟨k,a,b⟩)] at e
    by_cases g : i = 0
    · subst i
      exact (eq_base k).symm ▸ (clipped (r := none) (C := C) l hi a (.word A _) (by simp [later])
        (fun _ u => active_mem.mpr (active_here a u)) e)
    have f : Result s ω A C (base p.1) i (play (hours ω A i) (.inl p.1)) := by
      refine Result.lift (i := 0+1) ?_ (by decide) (by omega) hi.le
      rw [hours_step]
      exact (sweep_inside (r := none) (by omega : 0 < pieces s) a (.word A _) (by simp [later])
        fun _ k => active_mem.mpr (active_here a k)).res
    exact (eq_base k).symm ▸ f.clipped (by omega) hi l e
  rw [switch,ite_eq_right (by simp [entry,timeZero])] at e
  rcases lt_trichotomy i j with u|rfl|u
  · rw [hours_still (p := entry A (j,t)) (.inl u.le),
      show play _ _ = sweep A i v (.inr (entry A (j,t))) from rfl,
      sweep_quiet (by
        intro z _ a
        exact u.ne (congrArg (fun p : Point => p.2.1) a).symm)] at e
    contradiction
  · rw [hours_still (p := entry A (i,t)) (.inl (le_refl i))] at e
    exact clipped_enter l hi (.word A _) d e
  have f : Result s ω A C (entry A (j,t)) i (play (hours ω A i) (.inr (entry A (j,t)))) := by
    refine Result.lift (i := j+1) ?_ (by omega) u hi.le
    rw [hours_step,hours_still (.inl (le_refl j))]
    apply EndAt.res
    apply sweep_enter hj d (.word A (ω j))
    refine active_mem.mpr ⟨incident_mem.mpr ⟨_,d.2,?_⟩,o⟩
    unfold adjacent dst
    split <;> simp
  exact f.clipped (by omega) hi l e


end Room
end Trace
end Toth
