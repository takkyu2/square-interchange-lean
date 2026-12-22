module

public import Toth.Watch
public import Toth.Scan
public import Toth.Program

/-! Clipping to one finite region. Each boundary arrival is paired with the simultaneous departure. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

abbrev Station := Site ⊕ Point

def mirror : Point → Point
  | (x,i,none) => (x,i,none)
  | (x,i,some t) => (Equiv.swap t.1.1 (tip t.1) x,i,some t)

inductive Trip (s : ℝ) (ω : Sample) (U C : Set Site) : Point → Point → Prop
  | last {p q} : Hop s ω p q → Trip s ω U C p q
  | head {p q r} : Hop s ω p q → free U C q → Trip s ω U C q r → Trip s ω U C p r

variable {s : ℝ} {ω : Sample} {U C : Set Site} {A : Finset Site}
  {p q r : Point} {t u : Tick} {x : Site} {e : Edge} {i : ℕ}

@[simp] theorem mirror_base (x : Site) : mirror (base x) = base x := rfl

@[simp] theorem mirror_mirror (p) : mirror (mirror p) = p := by
  rcases p with ⟨x,i,_ | t⟩ <;> simp [mirror]

theorem Trip.append (h : Trip s ω U C p q) (f : free U C q) (k : Trip s ω U C q r) :
    Trip s ω U C p r := by
  induction h with
  | last a => exact .head a f k
  | head a b _ ih => exact .head a b (ih f k)

theorem Trip.unique (h : Trip s ω U C p q) (b : ¬free U C q)
    (k : Trip s ω U C p r) (a : ¬free U C r) : q = r := by
  induction h with
  | last h =>
    cases k with
    | last k => exact h.unique k
    | head k f _ => exact (b ((h.unique k).symm ▸ f)).elim
  | head h f g ih =>
    cases k with
    | last k => exact (a ((h.unique k) ▸ f)).elim
    | head k _ w => exact ih b ((h.unique k).symm ▸ w)

theorem Trip.path (h : Trip s ω U C p q) : Path s ω p q := by
  induction h with
  | last a => exact .single a
  | head a _ _ ih => exact .head a ih

def incident (A : Finset Site) :=
  A.biUnion fun x => (Finset.univ : Finset Dir).image (leg x)

theorem incident_mem : e ∈ incident A ↔ ∃ x ∈ A, adjacent x e := by
  simp only [incident,Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and]
  refine exists_congr fun x => and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨d,rfl⟩
    rcases d with ⟨a,b⟩
    cases a <;> simp [leg,adjacent,tip]
  intro h
  obtain ⟨d,_,hd⟩ := Finset.mem_image.mp (Pace.near_mem (p := base x) h)
  exact ⟨d,(Prod.mk.inj hd).2⟩

def port (s : ℝ) (ω : Sample) (U C : Set Site) (p : Point) :=
  (p.1 ∈ U ∧ p.1 ∈ C ∧ timeZero p) ∨
  ∃ i t, i < pieces s ∧ occurs (ω i) t ∧ door U t.1 ∧ p = entry U (i,t)

theorem wall_flip (U : Set Site) (e : Edge) :
    Equiv.swap e.1 (tip e) (dst U e) = src U e := by
  unfold dst src
  split <;> simp

theorem wall_mirror (U : Set Site) (i) (t : Tick) :
    mirror (entry U (i,t)) = (src U t.1,i,some t) := by
  simp [entry,mirror,wall_flip]

theorem port.inside (h : port s ω U C p) : p.1 ∈ U := by
  rcases h with h|⟨i,t,_,_,d,rfl⟩
  · exact h.1
  exact d.2

theorem port.closed (h : port s ω U C p) : ¬free U C (mirror p) := by
  rcases h with ⟨_,hc,h⟩|⟨i,t,_,_,d,rfl⟩
  · rw [eq_base h,mirror_base]
    exact fun e => e.2 ⟨rfl,rfl⟩ hc
  rw [wall_mirror]
  exact fun e => d.1 e.1

def gates (s : ℝ) (ω : Sample) (A : Finset Site) (C : Set Site) : Finset Point :=
  ((A.filter fun x => x ∈ C).image base) ∪ (Finset.range (pieces s)).biUnion fun i =>
    ((ticks (incident A) (ω i)).filter fun t => door A t.1).image (fun t => entry A (i,t))

theorem mem_gates : p ∈ gates s ω A C ↔ port s ω A C p := by
  simp only [gates,Finset.mem_union,Finset.mem_image,Finset.mem_filter,Finset.mem_biUnion,
    Finset.mem_range,mem_ticks]
  constructor
  · rintro (⟨x,⟨h,k⟩,rfl⟩|⟨i,a,t,⟨⟨_,b⟩,d⟩,rfl⟩)
    · exact .inl ⟨h,k,rfl,rfl⟩
    exact .inr ⟨i,t,a,b,d,rfl⟩
  rintro (⟨a,b,c⟩|⟨i,t,a,b,d,rfl⟩)
  · exact .inl ⟨_,⟨a,b⟩,(eq_base c).symm⟩
  refine .inr ⟨i,a,t,⟨⟨incident_mem.mpr ⟨_,d.2,?_⟩,b⟩,d⟩,rfl⟩
  unfold adjacent dst
  split <;> simp


def gate (U : Set Site) (i : ℕ) (t : Tick) : Station × Station :=
  if door U t.1 then (.inl (dst U t.1),.inr (entry U (i,t)))
  else (.inl t.1.1,.inl (tip t.1))

def ring (U : Set Site) (i : ℕ) (t : Tick) := Equiv.swap (gate U i t).1 (gate U i t).2

theorem ring_out (d : door U t.1) :
    ring U i t (.inr (entry U (i,t))) = .inl (dst U t.1) := by
  simp [ring,gate,d]

theorem ring_quiet (e : p ≠ entry U (i,t)) : ring U i t (.inr p) = .inr p := by
  unfold ring gate
  split <;> apply Equiv.swap_apply_of_ne_of_ne <;> simp [e]

theorem ring_far (a : ¬adjacent x t.1) : ring U i t (.inl x) = .inl x := by
  have b : x ≠ dst U t.1 := by
    unfold dst
    split <;> [exact (not_or.mp a).1; exact (not_or.mp a).2]
  unfold ring gate
  split <;> apply Equiv.swap_apply_of_ne_of_ne <;> simp [b,(not_or.mp a).1,(not_or.mp a).2]

theorem gate_move (h : x ∈ U) (a : adjacent x t.1) :
    dst U t.1 = x ∧ door U t.1 ∨
      Equiv.swap t.1.1 (tip t.1) x ∈ U ∧ ¬door U t.1 := by
  rcases a with h'|h' <;> subst x
  · by_cases e : tip t.1 ∈ U <;> simp [e,door,dst,src,h]
  by_cases e : t.1.1 ∈ U <;> simp [e,door,dst,src,h]

theorem ring_here (h : x ∈ U) (a : adjacent x t.1) :
    ring U i t (.inl x) =
      if Equiv.swap t.1.1 (tip t.1) x ∈ U then .inl (Equiv.swap t.1.1 (tip t.1) x)
      else .inr (x,i,some t) := by
  rcases gate_move h a with ⟨rfl,d⟩|⟨e,d⟩
  · simp only [ring,gate,d,ite_true,Equiv.swap_apply_left,wall_flip,ite_eq_right d.1]
    rfl
  simp only [ring,gate,ite_eq_right d,ite_eq_left e]
  rcases a with rfl|rfl <;> simp

def sweep (U : Set Site) (i : ℕ) (w : List Tick) := play (w.map (gate U i))

theorem sweep_cons (U : Set Site) (i : ℕ) (t : Tick) (w : List Tick) :
    sweep U i (t::w) = (ring U i t).trans (sweep U i w) := by
  unfold sweep ring
  rw [List.map_cons]
  cases gate U i t
  simp only [play]
  apply Equiv.ext
  intro z
  simp [Equiv.swap_apply_def]
  split_ifs <;> rfl

theorem sweep_quiet {w : List Tick} (h : ∀ t ∈ w, p ≠ entry U (i,t)) :
    sweep U i w (.inr p) = .inr p := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [sweep_cons,Equiv.trans_apply,ring_quiet (h t (.head _))]
    exact ih fun u hu => h _ (.tail _ hu)

end Room
end Trace
end Toth
