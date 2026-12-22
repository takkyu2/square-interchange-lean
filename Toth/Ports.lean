module

public import Toth.Deck

/-! The physical entrance-to-exit map is measurable, bijective, and can be read from finitely many clocks. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

open MeasureTheory Relation

variable {s : ℝ} {ω : Sample} {U C V : Set Site} {A : Finset Site}
  {p q r : Point} {x : Site} {t : Tick}

theorem port_of_tick (ht : Valid ω p) (e : p.2.2 = some t) (hi : p.2.1 < pieces s)
    (a : p.1 ∈ U) (b : (mirror p).1 ∉ U) : port s ω U C p := by
  rcases p with ⟨x,i,z⟩
  change z = _ at e
  subst z
  obtain ⟨h,o⟩ := ht t rfl
  refine .inr ⟨i,t,hi,o,?_⟩
  change x ∈ U at a
  change Equiv.swap t.1.1 (tip t.1) x ∉ U at b
  change adjacent x t.1 at h
  rcases h with rfl|rfl
  · rw [Equiv.swap_apply_left] at b
    simp [door,src,dst,entry,a,b]
  rw [Equiv.swap_apply_right] at b
  simp [door,src,dst,entry,a,b]

theorem port.smaller (h : port s ω U C p) (k : V ⊆ U) (a : p.1 ∈ V) :
    port s ω V C p := by
  rcases h with h|⟨i,t,b,c,d,rfl⟩
  · exact .inl ⟨a,h.2⟩
  refine port_of_tick (entry_valid (a := real ω) (g := (i,t)) c U) rfl b a ?_
  rw [wall_mirror]
  exact fun f => d.1 (k f)

theorem Trip.lastHop (h : Trip s ω U C p q) (e : p.1 ∈ U) :
    ∃ r, r.1 ∈ U ∧ Hop s ω r q := by
  induction h with
  | last k => exact ⟨_,e,k⟩
  | head _ b _ ih => exact ih b.1

theorem Trip.mirror_mem (h : Trip s ω U C p q) (e : p.1 ∈ U) : (mirror q).1 ∈ U := by
  obtain ⟨r,a,k⟩ := h.lastHop e
  rcases k.2 with ⟨_,rfl⟩|⟨t,_,rfl⟩
  · exact a
  simpa [mirror,jump] using a

theorem Trip.change (h : Trip s ω U C p q) (e : U ⊆ V) : Trip s ω V C p q := by
  induction h with
  | last k => exact .last k
  | head a b _ ih => exact .head a ⟨e b.1,b.2⟩ ih

theorem Trip.arrive (h : Trip s ω U C p q) (e : p.1 ∈ U) (a : q.1 ∉ U) (b : q.1 ∈ V)
    (d : (mirror q).1 ∉ V) : port s ω V C q := by
  obtain ⟨r,k,t⟩ := h.lastHop e
  have i := t.1
  have v := t.valid
  rcases t.2 with ⟨_,rfl⟩|⟨u,_,rfl⟩
  · exact (a k).elim
  exact port_of_tick v rfl i b d

def dest (s : ℝ) (ω : Sample) (A : Finset Site) (C : Set Site) (p : Point) :=
  if h : port s ω A C p then mirror (trip_exists h).choose else p

theorem port.destination (h : port s ω A C p) :
    port s ω A C (mirror (dest s ω A C p)) ∧ Trip s ω A C p (dest s ω A C p) := by
  rw [dest,dite_eq_left h,mirror_mirror]
  exact (trip_exists h).choose_spec

theorem port.stop (h : port s ω A C p) : ¬free A C (dest s ω A C p) := by
  simpa using h.destination.1.closed

theorem port.end_iff (h : port s ω A C p) :
    dest s ω A C p = q ↔ Trip s ω A C p q ∧ ¬free A C q := by
  refine ⟨by rintro rfl; exact ⟨h.destination.2,h.stop⟩,?_⟩
  exact fun k => h.destination.2.unique h.stop k.1 k.2

theorem dest_inj (s : ℝ) (ω : Sample) (A : Finset Site) (C : Set Site) :
    InjOn (dest s ω A C) {p | port s ω A C p} := by
  intro x hx y hy h
  let P := gates s ω A C
  let f := circuit s ω A C
  let u (z : Point) (hz : port s ω A C z) : Deck A P := .inr ⟨z,mem_gates.mpr hz⟩
  have k (z) (hz : port s ω A C z) :
      exitAt f (exits A P) (u z hz) = some (u _ hz.destination.1) := by
    apply ((circuit_ok s ω A C).trip (fun _ => mem_gates) _ _).mpr
    simp only [mirror_mirror]
    exact hz.destination.2
  have he : u x hx = u y hy := by
    apply exit_inj f (↑(exits A P)) (mem_exits.mpr ⟨_,rfl⟩) (mem_exits.mpr ⟨_,rfl⟩)
    rw [k _ hx,k _ hy]
    exact congrArg some (congrArg Sum.inr (Subtype.ext (congrArg mirror h)))
  exact congrArg Subtype.val (Sum.inr.inj he)

theorem dest_onto (h : port s ω A C q) :
    ∃ p, port s ω A C p ∧ dest s ω A C p = mirror q := by
  let P := gates s ω A C
  let f := circuit s ω A C
  let W : Set (Deck A P) := exits A P
  let v : P := ⟨q,mem_gates.mpr h⟩
  obtain ⟨⟨z,hz⟩,he⟩ := (induced f W).surjective ⟨.inr v,mem_exits.mpr ⟨v,rfl⟩⟩
  obtain ⟨a,rfl⟩ := mem_exits.mp hz
  have e : exitAt f W (.inr a) = some (.inr v) := by
    exact (port_exit f W ⟨.inr a,hz⟩).trans (congrArg some (congrArg Subtype.val he))
  have k := mem_gates.mp a.property
  exact ⟨_,k,k.end_iff.mpr ⟨((circuit_ok s ω A C).trip (fun _ => mem_gates) a v).mp e,
    h.closed⟩⟩


theorem trip_iff : Trip s ω U C p q ↔
    ∃ r, Hop s ω p r ∧ ReflTransGen (fun a b => free U C a ∧ Hop s ω a b) r q := by
  constructor
  · intro h
    induction h with
    | last k => exact ⟨_,k,.refl⟩
    | head a b _ ih =>
      obtain ⟨r,k,z⟩ := ih
      exact ⟨_,a,.head ⟨b,k⟩ z⟩
  rintro ⟨r,k,z⟩
  induction z with
  | refl => exact .last k
  | tail _ e ih => exact ih.append e.1 (.last e.2)

theorem measurable_trip (s : ℝ) (U C : Set Site) (p q : Point) :
    Measurable fun ω => Trip s ω U C p q := by
  simp_rw [trip_iff]
  exact Measurable.exists fun r => (measurable_hop s p r).and (measurable_path
    (R := fun ω a b => free U C a ∧ Hop s ω a b)
    (fun _ _ => measurable_const.and (measurable_hop _ _ _)) _ _)

theorem measurable_port (s : ℝ) (U C : Set Site) (p : Point) :
    Measurable fun ω => port s ω U C p := by
  refine measurable_const.or (Measurable.exists fun i => Measurable.exists fun t =>
    measurable_const.and (Measurable.and ?_ measurable_const))
  exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const
    ((measurable_pi_apply t.1).comp (measurable_pi_apply i)).fst)

theorem dest_iff (s : ℝ) (A : Finset Site) (C : Set Site) (p q : Point) (ω : Sample) :
    dest s ω A C p = q ↔ (port s ω A C p ∧ Trip s ω A C p q ∧ ¬free A C q) ∨
      (¬port s ω A C p ∧ p = q) := by
  by_cases h : port s ω A C p
  · simp only [h,h.end_iff,true_and,not_true,false_and,or_false]
  simp [dest,h]

theorem measurable_dest_eq (s : ℝ) (A : Finset Site) (C : Set Site) (p q : Point) :
    Measurable fun ω => dest s ω A C p = q := by
  simp_rw [dest_iff s A C p q]
  exact ((measurable_port _ _ _ _).and ((measurable_trip _ _ _ _ _).and measurable_const)).or
    ((measurable_port _ _ _ _).not.and measurable_const)

def book (s : ℝ) (ω : Sample) (A : Finset Site) (C : Set Site) :=
  (gates s ω A C).image fun p => (p,dest s ω A C p)

@[simp] theorem book_mem :
    (p,q) ∈ book s ω A C ↔ port s ω A C p ∧ Trip s ω A C p q ∧ ¬free A C q := by
  rw [book,Finset.mem_image]
  constructor
  · rintro ⟨r,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨mem_gates.mp h,((mem_gates.mp h).end_iff).mp rfl⟩
  exact fun h => ⟨p,mem_gates.mpr h.1,Prod.ext rfl (h.1.end_iff.mpr h.2)⟩

theorem measurable_book_eq (s : ℝ) (A : Finset Site) (C : Set Site)
    (B : Finset (Point × Point)) : Measurable fun ω => book s ω A C = B := by
  have e (ω) : book s ω A C = B ↔ ∀ p q, (p,q) ∈ book s ω A C ↔ (p,q) ∈ B := by
    simp [Finset.ext_iff]
  simp_rw [e,book_mem]
  exact Measurable.forall fun p => Measurable.forall fun q =>
    ((measurable_port _ _ _ _).and ((measurable_trip _ _ _ _ _).and measurable_const)).iff
      measurable_const


theorem dest_realized {P : Finset Point} {f : Equiv.Perm (Deck A P)}
    (h : Executes (period s ω A C) f) (e : ∀ z, z ∈ P ↔ port s ω A C z) (x y : P) :
    exitAt f (exits A P) (.inr x) = some (.inr y) ↔
      dest s ω A C x.val = mirror y.val := by
  rw [h.trip e,((e _).mp x.property).end_iff,and_iff_left ((e _).mp y.property).closed]

theorem dest_eq {ξ : Sample} (hg : gates s ω A C = gates s ξ A C)
    (he : period s ω A C = period s ξ A C) : dest s ω A C = dest s ξ A C := by
  have e (z) : z ∈ gates s ω A C ↔ port s ξ A C z := by rw [hg,mem_gates]
  have h : Executes (period s ξ A C) (circuit s ω A C) := by
    rw [← he]; exact circuit_ok _ _ _ _
  funext p
  by_cases t : p ∈ gates s ω A C
  · let x := (⟨p,t⟩ : ↥(gates s ω A C))
    let y := (⟨_,mem_gates.mpr (mem_gates.mp t).destination.1⟩ : ↥(gates s ω A C))
    have eq := (dest_realized (circuit_ok s ω A C) (fun _ => mem_gates) x y).symm.trans
      (dest_realized h e x y)
    have v := eq.mp (by simp [x,y])
    simpa [x,y] using v.symm
  have a : ¬ port s ω A C p := fun k => t (mem_gates.mpr k)
  have b : ¬ port s ξ A C p := fun k => t ((e p).mpr k)
  simp [dest,a,b]

theorem agrees {ξ : Sample} (h : ∀ i < pieces s, word (incident A) (ω i) =
    word (incident A) (ξ i)) (C : Set Site) : book s ω A C = book s ξ A C := by
  have g : gates s ω A C = gates s ξ A C := by
    unfold gates
    apply congrArg (fun x => ((A.filter fun y => y ∈ C).image base) ∪ x)
    refine Finset.biUnion_congr rfl ?_
    intro i hi
    have ht : ticks (incident A) (ω i) = ticks (incident A) (ξ i) := by
      ext t
      simp only [mem_ticks,← mem_word,h i (Finset.mem_range.mp hi)]
    rw [ht]
  have eq (n) (hn : n ≤ pieces s) : hours ω A n = hours ξ A n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hours,hours,ih (by omega),h _ hn]
  have e : period s ω A C = period s ξ A C := by rw [period,period,eq _ le_rfl]
  rw [book,book,dest_eq g e,g]

end Room
end Trace
end Toth
