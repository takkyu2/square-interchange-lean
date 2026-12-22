module

public import Toth.Room

/-! Correctness of one clipped slab, including entry in the middle of the slab. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

variable {s : ℝ} {ω : Sample} {U C : Set Site} {A : Finset Site}
  {p q : Point} {t u : Tick} {x : Site} {i : ℕ} {b : Station} {r : Option Tick}

def EndAt (s : ℝ) (ω : Sample) (U C : Set Site) (p : Point) (i : ℕ) : Station → Prop
  | .inl y => y ∈ U ∧ Trip s ω U C p (y,next s i,none)
  | .inr z => z.2.1 = i ∧ z.2.2 ≠ none ∧ port s ω U C z ∧ Trip s ω U C p (mirror z)

theorem EndAt.head (a : Hop s ω p q) (f : free U C q) (h : EndAt s ω U C q i b) :
    EndAt s ω U C p i b := by
  cases b with
  | inl y => exact ⟨h.1,.head a f h.2⟩
  | inr z => exact ⟨h.1,h.2.1,h.2.2.1,.head a f h.2.2.2⟩

def activeTick (A : Finset Site) (c : Layer) (u : Tick) :=
  u.1 ∈ incident A ∧ occurs c u

theorem active_mem {c : Layer} : t ∈ word (incident A) c ↔ activeTick A c t := mem_word

theorem active_here (hx : x ∈ A) (h : available ω (x,i,r) t) : activeTick A (ω i) t :=
  ⟨incident_mem.mpr ⟨x,hx,h.1⟩,h.2.1⟩

structure Times (A : Finset Site) (c : Layer) (w : List Tick) : Prop where
  strict : w.Pairwise (fun a b => ¬key c b ≤ key c a)
  present : ∀ a ∈ w, activeTick A c a
  suffix : ∀ a ∈ w, ∀ u, activeTick A c u → ¬key c u ≤ key c a → u ∈ w

variable {c : Layer} {w : List Tick}

theorem Times.word (A : Finset Site) (c : Layer) : Times A c (Toth.word (incident A) c) := by
  refine ⟨?_,fun _ h => active_mem.mp h,fun _ _ _ h _ => active_mem.mpr h⟩
  exact ((pairwise_word _ _).and (List.nodup_iff_pairwise_ne.mp
    (nodup_word _ _))).imp (fun h => fun e => h.2 ((tickOrder c).le_antisymm _ _ h.1 e))

theorem Times.rest (a : Times A c (t::w)) : Times A c w := by
  obtain ⟨o,h⟩ := List.pairwise_cons.mp a.strict
  refine ⟨h,fun _ k => a.present _ (.tail _ k),?_⟩
  intro u hu b hb e
  apply (List.mem_cons.mp (a.suffix u (.tail _ hu) b hb e)).resolve_left
  rintro rfl
  exact e (le_of_not_ge (o _ hu))

theorem Times.following (a : Times A c (t::w)) (u) (hu : u ∈ w) : later c (some t) u := by
  rintro v hv
  obtain rfl := Option.some.inj hv
  exact (List.pairwise_cons.mp a.strict).1 u hu

theorem Times.covers (a : Times A (ω i) (t::w)) (hx : x ∈ A) (u)
    (hu : available ω (x,i,some t) u) : u ∈ w := by
  have lt : ¬key (ω i) u ≤ key (ω i) t := hu.2.2 t rfl
  have m := a.suffix t (.head _) u (active_here hx hu) lt
  exact (List.mem_cons.mp m).resolve_left (fun e => lt (by rw [e]))

theorem sweep_inside (hi : i < pieces s) (hx : x ∈ A) (a : Times A (ω i) w)
    (after : ∀ t ∈ w, later (ω i) r t) (all : ∀ t, available ω (x,i,r) t → t ∈ w) :
    EndAt s ω A C (x,i,r) i (sweep A i w (.inl x)) := by
  induction w generalizing x r with
  | nil => exact ⟨hx,.last ⟨hi,.inl ⟨fun ⟨u,h⟩ => List.not_mem_nil (all u h),rfl⟩⟩⟩
  | cons t w ih =>
    rw [sweep_cons,Equiv.trans_apply]
    by_cases h : adjacent x t.1
    · have ho := (a.present t (.head _)).2
      have f : first ω (x,i,r) t := by
        refine ⟨⟨h,ho,after t (.head _)⟩,fun u hu => ?_⟩
        rcases List.mem_cons.mp (all _ hu) with rfl|e
        · exact le_refl (key (ω i) u)
        exact (show key (ω i) t ≤ key (ω i) u from
          le_of_not_ge ((List.pairwise_cons.mp a.strict).1 u e))
      have k : Hop s ω (x,i,r) (jump (x,i,r) t) := ⟨hi,.inr ⟨t,f,rfl⟩⟩
      rw [ring_here (U := A) hx h]
      split
      · rename_i hm
        exact EndAt.head k ⟨hm,by simp [timeZero,jump]⟩ (ih hm a.rest a.following (a.covers hm))
      rename_i no
      rw [sweep_quiet (by
        intro u hu e
        have eq : t = u := Option.some.inj (congrArg (fun a : Point => a.2.2) e)
        subst u
        exact (List.pairwise_cons.mp a.strict).1 _ hu le_rfl)]
      obtain ⟨eq,d⟩ := (gate_move (U := A) hx h).resolve_right (fun q => no q.1)
      exact ⟨rfl,by simp,.inr ⟨i,t,hi,ho,d,by simp [entry,eq]⟩,.last k⟩
    rw [ring_far h]
    exact ih hx a.rest (fun u hu => after u (.tail _ hu)) (fun u hu =>
      (List.mem_cons.mp (all _ hu)).resolve_left fun e => h (e ▸ hu.1))

theorem sweep_enter (hi : i < pieces s) (hd : door A t.1) (a : Times A (ω i) w)
    (ht : t ∈ w) :
    EndAt s ω A C (entry A (i,t)) i (sweep A i w (.inr (entry A (i,t)))) := by
  induction w with
  | nil => contradiction
  | cons u w ih =>
    rw [sweep_cons,Equiv.trans_apply]
    rcases List.mem_cons.mp ht with rfl|h
    · rw [ring_out hd]
      exact sweep_inside hi hd.2 a.rest a.following (a.covers hd.2)
    have e : entry A (i,t) ≠ entry A (i,u) := by
      intro q
      have eq : t = u := Option.some.inj (congrArg (fun a : Point => a.2.2) q)
      subst u
      exact (List.pairwise_cons.mp a.strict).1 _ h le_rfl
    rw [ring_quiet e]
    exact ih a.rest h


def hours (ω : Sample) (A : Finset Site) : ℕ → List (Station × Station)
  | 0 => []
  | n+1 => hours ω A n ++ (word (incident A) (ω n)).map (gate A n)

theorem hours_step (ω : Sample) (A : Finset Site) (n) (a : Station) :
    play (hours ω A (n+1)) a =
    sweep A n (word (incident A) (ω n)) (play (hours ω A n) a) := by
  rw [hours,play_append]
  rfl

def Result (s : ℝ) (ω : Sample) (U C : Set Site) (p : Point) (n : ℕ) : Station → Prop
  | .inl y => y ∈ U ∧ Trip s ω U C p (y,(if n < pieces s then n else 0),none)
  | .inr z => z.2.1 < n ∧ z.2.2 ≠ none ∧ port s ω U C z ∧ Trip s ω U C p (mirror z)

theorem EndAt.res (h : EndAt s ω U C p i b) : Result s ω U C p (i+1) b := by
  cases b with
  | inl y => exact h
  | inr z => exact ⟨by rw [h.1]; omega,h.2⟩

theorem Result.extend (h : Result s ω A C p i b) (hi : i < pieces s) (a : 0 < i) :
    Result s ω A C p (i+1) (sweep A i (word (incident A) (ω i)) b) := by
  cases b with
  | inl x =>
    obtain ⟨hx,t⟩ := h
    rw [ite_eq_left hi] at t
    have g : free A C (x,i,none) := ⟨hx,fun e => (a.ne' e.1).elim⟩
    have l : EndAt s ω A C (x,i,none) i
        (sweep A i (word (incident A) (ω i)) (.inl x)) :=
      sweep_inside hi hx (.word A (ω i)) (by simp [later])
        (fun _ k => active_mem.mpr (active_here hx k))
    apply EndAt.res
    generalize sweep A i (word (incident A) (ω i)) (.inl x) = b at l ⊢
    cases b with
    | inl y => exact ⟨l.1,t.append g l.2⟩
    | inr z => exact ⟨l.1,l.2.1,l.2.2.1,t.append g l.2.2.2⟩
  | inr z =>
    have hz : z.2.1 < i := h.1
    rw [sweep_quiet (fun u _ e => hz.ne (congrArg (fun p : Point => p.2.1) e))]
    exact ⟨hz.trans (Nat.lt_succ_self _),h.2⟩

theorem Result.lift {n : ℕ} (h : Result s ω A C p i (play (hours ω A i) b))
    (hi : 0 < i) (he : i ≤ n) (hn : n ≤ pieces s) :
    Result s ω A C p n (play (hours ω A n) b) := by
  induction n,he using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    rw [hours_step]
    exact (ih (by omega)).extend hn (hi.trans_le hk)

theorem hours_inside (s : ℝ) (ω : Sample) (hx : x ∈ A) :
    Result s ω A C (base x) (pieces s) (play (hours ω A (pieces s)) (.inl x)) := by
  have he : 0 < pieces s := by simp [pieces]
  refine Result.lift (i := 0+1) ?_ (by decide) he le_rfl
  rw [hours_step]
  exact (sweep_inside (r := none) he hx (.word A (ω 0)) (by simp [later])
    fun _ k => active_mem.mpr (active_here hx k)).res

theorem hours_still (h : i ≤ p.2.1 ∨ p.2.2 = none) :
    play (hours ω A i) (.inr p) = .inr p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [hours_step,ih (h.imp_left (Nat.le_of_succ_le))]
    apply sweep_quiet
    intro u _ e
    rw [e] at h
    simp [entry] at h

theorem hours_enter (hi : i < pieces s) (h : door A t.1) (o : occurs (ω i) t) :
    Result s ω A C (entry A (i,t)) (pieces s)
      (play (hours ω A (pieces s)) (.inr (entry A (i,t)))) := by
  refine Result.lift (i := i+1) ?_ (by omega) hi le_rfl
  rw [hours_step,hours_still (.inl (le_refl i))]
  apply EndAt.res
  apply sweep_enter hi h (.word A (ω i))
  refine active_mem.mpr ⟨incident_mem.mpr ⟨_,h.2,?_⟩,o⟩
  unfold adjacent dst
  split <;> simp

end Room
end Trace
end Toth
