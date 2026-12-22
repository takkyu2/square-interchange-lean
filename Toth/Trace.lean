module

public import Toth.Orbits
public import Toth.OnePeriod

/-! An exact trace of the period at every ring, with deterministic slab boundaries. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Trace

abbrev Point := Site × ℕ × Option Tick

def base (x : Site) : Point := (x,0,none)

def timeZero (p : Point) := p.2.1 = 0 ∧ p.2.2 = none

def adjacent (x : Site) (e : Edge) : Prop := x = e.1 ∨ x = tip e

def occurs (c : Layer) (t : Tick) := t.2 < (c t.1).1

def later (c : Layer) (r : Option Tick) (t : Tick) :=
  ∀ u, r = some u → ¬ (tickOrder c).le t u

def available (ω : Sample) (p : Point) (t : Tick) :=
  adjacent p.1 t.1 ∧ occurs (ω p.2.1) t ∧ later (ω p.2.1) p.2.2 t

def first (ω : Sample) (p : Point) (t : Tick) :=
  available ω p t ∧ ∀ u, available ω p u → (tickOrder (ω p.2.1)).le t u

def jump (p : Point) (t : Tick) : Point :=
  (Equiv.swap t.1.1 (tip t.1) p.1,p.2.1,some t)

def next (s : ℝ) (i : ℕ) : ℕ := if i+1 < pieces s then i+1 else 0

def advance (s : ℝ) (p : Point) : Point := (p.1,next s p.2.1,none)

def Hop (s : ℝ) (ω : Sample) (p q : Point) : Prop :=
  p.2.1 < pieces s ∧
    (((¬ ∃ t, available ω p t) ∧ q = advance s p) ∨ (∃ t, first ω p t ∧ q = jump p t))

variable {s : ℝ} {ω : Sample} {p q r : Point} {t u : Tick}

theorem first.unique (a : first ω p t) (b : first ω p u) : t = u := by
  exact (tickOrder (ω p.2.1)).le_antisymm _ _ (a.2 u b.1) (b.2 t a.1)

theorem Hop.unique (a : Hop s ω p q) (b : Hop s ω p r) : q = r := by
  rcases a.2 with ⟨hn,rfl⟩|⟨u,hu,rfl⟩ <;> rcases b.2 with ⟨hm,rfl⟩|⟨v,hv,rfl⟩
  · rfl
  · exact (hn ⟨_,hv.1⟩).elim
  · exact (hm ⟨_,hu.1⟩).elim
  rw [hu.unique hv]

theorem measurable_available (p : Point) (t : Tick) :
    Measurable fun ω => available ω p t := by
  refine measurable_const.and (Measurable.and ?_ ?_)
  · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const
      ((measurable_pi_apply t.1).comp (measurable_pi_apply p.2.1)).fst)
  exact Measurable.forall fun u => measurable_const.imp
    ((measurable_order t u).not.comp (measurable_pi_apply p.2.1))

theorem measurable_hop (s : ℝ) (p q : Point) : Measurable fun ω => Hop s ω p q :=
  measurable_const.and (((Measurable.exists (measurable_available p)).not.and measurable_const).or
    (Measurable.exists fun t => ((measurable_available p t).and (Measurable.forall
      fun u => (measurable_available p u).imp
        ((measurable_order t u).comp (measurable_pi_apply _)))).and measurable_const))

abbrev Path (s : ℝ) (ω : Sample) := Relation.ReflTransGen (Hop s ω)

inductive Leg (s : ℝ) (ω : Sample) : Point → Point → Prop
  | last {a b} : Hop s ω a b → Leg s ω a b
  | head {a b c} : Hop s ω a b → ¬ timeZero b → Leg s ω b c → Leg s ω a c

theorem Leg.path (h : Leg s ω p q) : Path s ω p q := by
  induction h with
  | last h => exact .single h
  | head h _ _ ih => exact .head h ih

theorem Leg.append (h : Leg s ω p q) (hn : ¬ timeZero q) (g : Leg s ω q r) :
    Leg s ω p r := by
  induction h with
  | last h => exact .head h hn g
  | head h ho _ ih => exact .head h ho (ih hn g)

theorem Leg.unique {a b : Site} (h : Leg s ω p (base a)) (g : Leg s ω p (base b)) :
    a = b := by
  generalize ha : base a = u at h
  induction h with
  | last h =>
    cases g with
    | last k => exact congrArg Prod.fst (ha.trans (h.unique k))
    | head k hn _ =>
      obtain rfl := ha.trans (h.unique k)
      exact (hn ⟨rfl,rfl⟩).elim
  | head h hn _ ih =>
    cases g with
    | last k =>
      rw [h.unique k] at hn
      exact (hn ⟨rfl,rfl⟩).elim
    | head k _ g =>
      obtain rfl := h.unique k
      exact ih g ha

def live (c : Layer) (S : Finset Site) (t : Tick) := t.1.1 ∈ S ∧ occurs c t

theorem in_closed {S : Finset Site} {c : Layer} {x : Site} (cl : ClosedLayer c S) (hx : x ∈ S)
    (ht : adjacent x t.1) (ha : occurs c t) : live c S t := by
  refine ⟨?_,ha⟩
  rcases ht with he|he
  · rwa [← he]
  exact (cl _ (Nat.zero_lt_of_lt ha)).mpr (he ▸ hx)

theorem word_leg {i : ℕ} (hi : i < pieces s) {S : Finset Site} (cl : ClosedLayer (ω i) S)
    (w : List Tick) {x : Site} (hx : x ∈ S) {r : Option Tick}
    (hs : w.Pairwise (fun a b => ¬ (tickOrder (ω i)).le b a))
    (hl : ∀ t ∈ w, live (ω i) S t ∧ later (ω i) r t)
    (he : ∀ t, available ω (x,i,r) t → t ∈ w)
    (ho : ∀ t ∈ w, ∀ u, live (ω i) S u → ¬ (tickOrder (ω i)).le u t → u ∈ w) :
    Leg s ω (x,i,r) (run tip w x,next s i,none) := by
  induction w generalizing x r with
  | nil => exact .last ⟨hi,.inl ⟨fun ⟨t,h⟩ => List.not_mem_nil (he t h),rfl⟩⟩
  | cons t w ih =>
    obtain ⟨ht,hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨⟨hm,ha⟩,hp⟩ := hl t (.head _)
    have rest (a) (hu : a ∈ w) : live (ω i) S a ∧ later (ω i) r a := hl _ (.tail _ hu)
    have out (a) (hu : a ∈ w) (b) (hb : live (ω i) S b) (hle : ¬ key (ω i) b ≤ key (ω i) a) : b ∈ w := by
      apply (List.mem_cons.mp (ho a (.tail _ hu) b hb hle)).resolve_left
      rintro rfl
      exact hle (le_of_not_ge (ht _ hu))
    by_cases h : adjacent x t.1
    · have f : first ω (x,i,r) t := by
        refine ⟨⟨h,ha,hp⟩,fun u hu => ?_⟩
        rcases List.mem_cons.mp (he _ hu) with rfl|e
        · exact le_refl (key (ω i) u)
        exact (show key (ω i) t ≤ key (ω i) u from le_of_not_ge (ht u e))
      have mem : Equiv.swap t.1.1 (tip t.1) x ∈ S := by
        have htip := (cl _ (Nat.zero_lt_of_lt ha)).mp hm
        rw [Equiv.swap_apply_def]
        split_ifs <;> assumption
      refine Leg.head (b := jump (x,i,r) t) ⟨hi,.inr ⟨t,f,rfl⟩⟩ (by simp [jump,timeZero]) ?_
      refine ih mem hs' ?_ ?_ out
      · intro a hu
        exact ⟨(rest _ hu).1,by rintro u e; obtain rfl := Option.some.inj e; exact ht _ hu⟩
      intro u hu
      have lt : ¬ key (ω i) u ≤ key (ω i) t := hu.2.2 t rfl
      have m := ho t (.head _) u (in_closed cl mem hu.1 hu.2.1) lt
      exact (List.mem_cons.mp m).resolve_left (fun e => lt (by rw [e]))
    have eq := Equiv.swap_apply_of_ne_of_ne (not_or.mp h).1 (not_or.mp h).2
    simp only [run,List.foldl_cons,eq]
    exact ih hx hs' rest (fun a hu => (List.mem_cons.mp (he a hu)).resolve_left
      fun e => h (e ▸ hu.1)) out


theorem layer_leg {i : ℕ} (hi : i < pieces s) (h : Regular (ω i)) (x : Site) :
    ∃ y, Leg s ω (x,i,none) (y,next s i,none) ∧ ∀ᶠ L in atTop, slab L (ω i) x = y := by
  obtain ⟨n,hn⟩ := h x
  obtain ⟨S,cl,hx,_⟩ := hn.closed
  refine ⟨_,?_,(cl.stable hx).1⟩
  have m (t : Tick) : t ∈ word (localEdges S) (ω i) ↔ live (ω i) S t := by
    simp [live,occurs,localEdges]
  refine word_leg hi cl _ hx ?_ (fun _ ht => ⟨(m _).mp ht,by simp [later]⟩)
    (fun _ ht => (m _).mpr (in_closed cl hx ht.1 ht.2.1)) (fun _ _ _ hu _ => (m _).mpr hu)
  exact ((pairwise_word _ _).and (List.nodup_iff_pairwise_ne.mp
    (nodup_word _ _))).imp (fun h => fun e => h.2 ((tickOrder (ω i)).le_antisymm _ _ h.1 e))

theorem period_leg (h : ∀ i, Regular (ω i)) (s : ℝ) (x : Site) :
    Leg s ω (base x) (base (plane s ω x)) := by
  have portion (m : ℕ) (hm : m < pieces s) :
      ∃ y, Leg s ω (base x) (y,next s m,none) ∧
        ∀ᶠ L in atTop, (List.range (m+1)).foldl (fun a i => slab L (ω i) a) x = y := by
    induction m with
    | zero => exact layer_leg hm (h 0) x
    | succ m ih =>
      obtain ⟨y,hy,hl⟩ := ih (by omega)
      obtain ⟨z,hz,hz'⟩ := layer_leg hm (h _) y
      rw [show next s m = m+1 from ite_eq_left hm] at hy
      refine ⟨z,hy.append (by simp [timeZero]) hz,?_⟩
      filter_upwards [hl,hz'] with L e f
      rw [List.range_succ,List.foldl_append,e]
      exact f
  obtain ⟨y,hy,hl⟩ := portion (pieces s-1) (by unfold pieces; omega)
  rw [show pieces s-1+1 = pieces s from by unfold pieces; omega] at hl
  rw [eq_plane_of_eventually (s := s) (ω := ω) hl]
  rw [show next s (pieces s-1) = 0 from by simp [next]; omega] at hy
  exact hy


theorem base_path (h : ∀ i, Regular (ω i)) (s : ℝ) (x : Site) (k : ℕ) :
    Path s ω (base x) (base ((plane s ω)^[k] x)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (period_leg h _ _).path

theorem leads (h : ∀ i, Regular (ω i)) {x : Site} (e : Path s ω (base x) q) :
    ∃ z, Reach (plane s ω) x z ∧ Leg s ω q (base z) := by
  induction e with
  | refl => exact ⟨_,.step ..,period_leg h s x⟩
  | tail _ he ih =>
    obtain ⟨z,hz,hl⟩ := ih
    cases hl with
    | last ha =>
      rw [he.unique ha]
      exact ⟨_,hz.trans (.step ..),period_leg h s z⟩
    | head ha _ hl =>
      rw [he.unique ha]
      exact ⟨_,hz,hl⟩

theorem same_orbit (h : ∀ i, Regular (ω i)) {x y : Site}
    (a : Path s ω (base x) q) (b : Path s ω (base y) q) :
    Reach (plane s ω) x y ∨ Reach (plane s ω) y x := by
  obtain ⟨u,hu,tu⟩ := leads h a
  obtain ⟨v,hv,tv⟩ := leads h b
  obtain rfl := tu.unique tv
  exact Reach.fork (stable_plane h).1.1 hu hv

end Trace
end Toth
