module

public import Toth.Chronology

/-! Every port is released by exactly one pulse. The whole calendar acts on a finite set. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

open Slots Slots.Cuts

variable {s : ℝ} {ω ζ : Sample} {A : Finset Site} {C : Set Site} {i : Block s} {t : Tick}

abbrev Board (s : ℝ) (A : Finset Site) (ω : Sample) (C : Set Site) := Deck A (gates s ω A C)
abbrev ribbon (s : ℝ) (A : Finset Site) (ω : Sample) (C : Set Site) :=
  exits A (gates s ω A C)

theorem sound_active (j : Row s A ω) (h : t ∈ sounds j) :
    door A t.1 ∧ occurs (ω j.1) t :=
  ((mem_word.mp (portion_mem.mp h).1).imp walls_iff.mp id)

theorem sound_image (j : Row s A ω) (C : Set Site) {l : List Tick}
    (h : ∀ t ∈ l, t ∈ sounds j) (u : Board s A ω C) :
    ∃ v : Board s A ω C, val v = sweep A j.1 l (val u) := by
  induction l generalizing u with
  | nil => exact ⟨u,rfl⟩
  | cons t l ih =>
    obtain ⟨hd,ho⟩ := sound_active j (h _ (.head _))
    have g : entry A (j.1.val,t) ∈ gates s ω A C :=
      mem_gates.mpr (.inr ⟨_,_,Finset.mem_range.mp j.1.property,ho,hd,rfl⟩)
    rw [sweep_cons,Equiv.trans_apply]
    suffices m : ∃ v : Board s A ω C, val v = ring A j.1 t (val u) by
      obtain ⟨v,hv⟩ := m
      rw [← hv]
      exact ih (fun z k => h _ (.tail _ k)) v
    rw [ring,gate,ite_eq_left hd,Equiv.swap_apply_def]
    split
    · exact ⟨.inr ⟨_,g⟩,rfl⟩
    split
    · exact ⟨.inl ⟨_,hd.2⟩,rfl⟩
    exact ⟨u,rfl⟩

theorem initial_image (u : Board s A ω C) :
    ∃ v : Board s A ω C, val v = openCuts A C (val u) := by
  rcases u with x|p
  · by_cases k : x.val ∈ C
    · refine ⟨.inr ⟨base x.val,mem_gates.mpr (.inl ⟨x.property,k,rfl,rfl⟩)⟩,?_⟩
      exact (ite_eq_left (show x.val ∈ (A:Set Site) ∩ C from ⟨x.property,k⟩)).symm
    refine ⟨.inl x,?_⟩
    exact (ite_eq_right (show x.val ∉ (A:Set Site) ∩ C from fun a => k a.2)).symm
  by_cases k : timeZero p.val ∧ p.val.1 ∈ (A:Set Site) ∩ C
  · exact ⟨.inl ⟨_,k.2.1⟩,(ite_eq_left k).symm⟩
  exact ⟨.inr p,(ite_eq_right k).symm⟩

theorem pulse_exists (j : Row s A ω) (C : Set Site) :
    ∃ f : Equiv.Perm (Board s A ω C), Executes (pulse C j) f := by
  apply realizes
  intro u
  unfold pulse
  split
  · rename_i h
    rw [early_silent _ h]
    exact initial_image u
  exact sound_image j C (fun _ => id) u

def release (C : Set Site) (j : Row s A ω) := (pulse_exists j C).choose

theorem release_val (j : Row s A ω) (u : Board s A ω C) :
    val (release C j u) = pulse C j (val u) := (pulse_exists j C).choose_spec _

theorem trigger {p : ↥(gates s ω A C)} {j : Row s A ω} {x : Site}
    (h : pulse C j (.inr p.val) = .inl x)
    (k : ∀ l : Row s A ω, l ≠ j → pulse C l (.inr p.val) = .inr p.val) :
    Triggers (ribbon s A ω C) (release C) (.inr p) j := by
  refine ⟨mem_exits.mpr ⟨_,rfl⟩,?_,fun l hl => val_inj ((release_val ..).trans (k l hl))⟩
  intro e
  obtain ⟨q,t⟩ := mem_exits.mp e
  have u := release_val j (.inr p)
  rw [t] at u
  exact Sum.inr_ne_inl (u.trans h)

theorem cut_trigger {p : ↥(gates s ω A C)} (h : timeZero p.val) :
    Triggers (ribbon s A ω C) (release C) (.inr p) (first s A ω) := by
  have e := mem_gates.mp p.property
  have a : p.val.1 ∈ (A:Set Site) ∩ C := by
    rcases e with e|⟨i,t,_,_,_,k⟩
    · exact ⟨e.1,e.2.1⟩
    rw [k] at h
    exact absurd h.2 (by simp [entry])
  apply trigger (x := p.val.1)
  · have t : early (first s A ω) := ⟨rfl,rfl⟩
    rw [pulse,ite_eq_left t,early_silent _ t]
    exact ite_eq_left (And.intro h a)
  intro l k
  rw [pulse,ite_eq_right (mt (early_iff l).mp k)]
  apply sweep_quiet
  intro t _ u
  exact (by rw [u] at h;exact absurd h.2 (by simp [entry]))

def atTick (A : Finset Site) (ω : Sample) (i : Block s) (t : Tick) : Row s A ω :=
  ⟨i,number (walls A) (ω i) (time (ω i) t)⟩

theorem tick_trigger (b : Distinct ω) {p : ↥(gates s ω A C)}
    (m : t ∈ word (walls A) (ω i)) (e : p.val = entry A (i.val,t)) :
    Triggers (ribbon s A ω C) (release C) (.inr p) (atTick A ω i t) := by
  apply trigger (x := dst A t.1)
  · have z : ¬early (atTick A ω i t) := fun a => (number_pos m).ne' a.2
    rw [pulse,ite_eq_right z,chime,e]
    have u : sounds (atTick A ω i t) = [t] := sole m (b _)
    rw [u,sweep_cons,Equiv.trans_apply]
    exact ring_out (i := i.val) (walls_iff.mp (mem_word.mp m).1)
  intro l k
  rw [pulse,e]
  split
  · rename_i g
    rw [early_silent _ g]
    exact ite_eq_right (by simp [timeZero,entry])
  apply sweep_quiet
  intro u hu v
  have e' := congrArg Prod.snd v
  change (i.val,some t) = (l.1.val,some u) at e'
  obtain ⟨a,rfl⟩ : i = l.1 ∧ t = u :=
    ⟨Subtype.ext (congrArg Prod.fst e'),Option.some.inj (congrArg Prod.snd e')⟩
  subst i
  exact k (Sigma.ext rfl (heq_of_eq (Eq.symm (portion_mem.mp hu).2)))

theorem pulses (b : Distinct ω) (A : Finset Site) (C : Set Site) (s : ℝ) :
    Pulses (ribbon s A ω C) (release C) (rows s A ω) := by
  intro x hx
  obtain ⟨p,rfl⟩ := mem_exits.mp hx
  rcases mem_gates.mp p.property with e|⟨i,t,hi,h,d,u⟩
  · exact ⟨_,in_rows _,cut_trigger e.2.2⟩
  let j : Block s := ⟨i,Finset.mem_range.mpr hi⟩
  exact ⟨_,in_rows _,tick_trigger (i := j) b (mem_word.mpr ⟨walls_iff.mpr d,h⟩) u⟩


variable {P : Finset Point}

def contact (A : Finset Site) (P : Finset Point) (e : core A) :
    Deck A P × Deck A P :=
  (.inl ⟨_,(core_iff.mp e.property).1⟩,.inl ⟨_,(core_iff.mp e.property).2⟩)

theorem Executes.trans {a b : Equiv.Perm Station} {p q : Equiv.Perm (Deck A P)}
    (h : Executes a p) (k : Executes b q) : Executes (a.trans b) (p.trans q) := by
  intro z
  rw [Equiv.trans_apply,Equiv.trans_apply,k,h]

theorem contact_swap (x y : Deck A P) :
    Executes (@Equiv.swap Station (fun a b => propDecidable (a=b)) (val x) (val y))
      (@Equiv.swap (Deck A P) (fun a b => propDecidable (a=b)) x y) := by
  intro z
  simp only [Equiv.swap_apply_def,val_inj.eq_iff]
  split_ifs <;> rfl

theorem run_inside (A : Finset Site) (P : Finset Point) (w : List (core A)) :
    Executes (runWord (needle A) w) (runWord (contact A P) w) := by
  induction w with
  | nil => exact fun _ => rfl
  | cons e l ih =>
    exact (contact_swap (contact A P e).1 (contact A P e).2).trans ih

theorem release_chain (C : Set Site) (w : Row s A ω → List (core A)) (L : List (Row s A ω)) :
    Executes (chain (needle A) (pulse C) w L)
      (chain (contact A (gates s ω A C)) (release C) w L) := by
  induction L with
  | nil => exact fun _ => rfl
  | cons j L ih =>
    have k : Executes (pulse C j) (release C j) := release_val _
    exact k.trans ((run_inside A _ (w j)).trans ih)

theorem actual (a : Distinct ω) (b : Distinct (replace (core A) ω ζ)) (C : Set Site) (s : ℝ) :
    Executes (period s (replace (core A) ω ζ) A C)
      (chain (contact A (gates s ω A C)) (release C) (inside s A ω ζ) (rows s A ω)) := by
  rw [← pulse_all a b]
  exact release_chain _ _ _


end Room
end Trace
end Toth
