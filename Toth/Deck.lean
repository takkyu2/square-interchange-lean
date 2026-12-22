module

public import Toth.Sweep

/-! Time-zero gates, finite restriction of the cyclic circuit and physical interpretation of its first return. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

variable {s : ℝ} {ω : Sample} {U C : Set Site} {A : Finset Site}
  {p q : Point} {x : Site} {P : Finset Point} {a : Station}

def switch (U C : Set Site) : Station → Station
  | .inl x => if x ∈ U ∩ C then .inr (base x) else .inl x
  | .inr p => if timeZero p ∧ p.1 ∈ U ∩ C then .inl p.1 else .inr p

theorem switch_inv (U C : Set Site) : Involutive (switch U C) := by
  rintro (x|p)
  · by_cases h : x ∈ U ∩ C <;> simp [switch,h,base,timeZero]
  by_cases h : timeZero p ∧ p.1 ∈ U ∩ C
  · rw [switch,ite_eq_left h,switch,ite_eq_left h.2,← eq_base h.1]
  rw [switch,ite_eq_right h,switch,ite_eq_right h]

def openCuts (U C : Set Site) := (switch_inv U C).toPerm

def period (s : ℝ) (ω : Sample) (A : Finset Site) (C : Set Site) : Equiv.Perm Station :=
  (openCuts A C).trans (play (hours ω A (pieces s)))

def View (s : ℝ) (ω : Sample) (U C : Set Site) (p : Point) : Station → Prop
  | .inl x => x ∈ U ∧ Trip s ω U C p (base x)
  | .inr z => port s ω U C z ∧ Trip s ω U C p (mirror z)

theorem Result.view (h : Result s ω U C p (pieces s) a) : View s ω U C p a := by
  cases a with
  | inl x => exact ⟨h.1,by simpa [base] using h.2⟩
  | inr z => exact h.2.2

theorem View.append (h : Trip s ω U C p q) (e : free U C q) (g : View s ω U C q a) :
    View s ω U C p a := by
  cases a with
  | inl x => exact ⟨g.1,h.append e g.2⟩
  | inr z => exact ⟨g.1,h.append e g.2⟩

theorem period_port (h : port s ω A C p) :
    View s ω A C p (period s ω A C (.inr p)) := by
  change View s ω A C p (play _ (switch A C (.inr p)))
  rcases h with ⟨a,b,e⟩ | ⟨i,t,hi,o,d,rfl⟩
  · rw [switch,ite_eq_left (show timeZero p ∧ p.1 ∈ (A : Set Site) ∩ C from ⟨e,a,b⟩)]
    exact (eq_base e).symm ▸ (hours_inside (C := C) s ω a).view
  rw [switch,ite_eq_right (by simp [entry,timeZero])]
  exact (hours_enter hi d o).view

theorem period_open (hx : x ∈ A) (b : x ∉ C) (s : ℝ) (ω : Sample) :
    View s ω A C (base x) (period s ω A C (.inl x)) := by
  change View s ω A C (base x) (play _ (switch A C (.inl x)))
  rw [switch,ite_eq_right (fun h => b h.2)]
  exact (hours_inside s ω hx).view

theorem period_cut (hx : x ∈ A) (b : x ∈ C) (s : ℝ) (ω : Sample) :
    period s ω A C (.inl x) = .inr (base x) := by
  change play _ (switch A C (.inl x)) = _
  rw [switch,ite_eq_left (show x ∈ (A : Set Site) ∩ C from ⟨hx,b⟩),hours_still (.inr rfl)]

theorem View.next (e : View s ω A C p (.inl x)) :
    View s ω A C p (period s ω A C (.inl x)) := by
  by_cases h : x ∈ C
  · rw [period_cut e.1 h]
    exact ⟨.inl ⟨e.1,h,rfl,rfl⟩,e.2⟩
  exact View.append e.2 ⟨e.1,fun _ => h⟩ (period_open e.1 h _ _)

abbrev Deck (A : Finset Site) (P : Finset Point) := ↥A ⊕ ↥P

def val : Deck A P → Station := Sum.map Subtype.val Subtype.val

theorem val_inj : Injective (val (A := A) (P := P)) := by
  rintro (x|x) (y|y) h <;> simp [val] at h ⊢ <;> exact h

def exits (A : Finset Site) (P : Finset Point) : Finset (Deck A P) :=
  Finset.univ.image Sum.inr

theorem mem_exits {z : Deck A P} : z ∈ exits A P ↔ ∃ p, z = .inr p := by
  simp [exits,eq_comm]

theorem exits_card (A : Finset Site) (P : Finset Point) : (exits A P).card = P.card := by
  simp [exits,Finset.card_image_of_injective _ Sum.inr_injective]

theorem View.image (h : View s ω A C p a) :
    ∃ z : Deck A (gates s ω A C), val z = a := by
  cases a with
  | inl x => exact ⟨.inl ⟨_,h.1⟩,rfl⟩
  | inr q => exact ⟨.inr ⟨_,mem_gates.mpr h.1⟩,rfl⟩

def Executes (a : Equiv.Perm Station) (f : Equiv.Perm (Deck A P)) : Prop :=
  ∀ z, val (f z) = a (val z)

theorem realizes (a : Equiv.Perm Station)
    (h : ∀ z : Deck A P, ∃ b : Deck A P, val b = a (val z)) :
    ∃ f : Equiv.Perm (Deck A P), Executes a f := by
  choose f hf using h
  have inj : Injective f := by
    intro x y e
    exact val_inj (a.injective ((hf x).symm.trans (by rw [e,hf])))
  exact ⟨Equiv.ofBijective f inj.bijective_of_finite,hf⟩

theorem circuit_exists (s : ℝ) (ω : Sample) (A : Finset Site) (C : Set Site) :
    ∃ f : Equiv.Perm (Deck A (gates s ω A C)), Executes (period s ω A C) f := by
  apply realizes
  rintro (x|p)
  · change ∃ b, val b = period s ω A C (.inl x.val)
    by_cases h : x.val ∈ C
    · rw [period_cut x.property h]
      exact ⟨.inr ⟨_,mem_gates.mpr (.inl ⟨x.property,h,rfl,rfl⟩)⟩,rfl⟩
    exact (period_open x.property h s ω).image
  exact (period_port (mem_gates.mp p.property)).image

def circuit (s : ℝ) (ω : Sample) (A : Finset Site) (C : Set Site) :=
  (circuit_exists s ω A C).choose

theorem circuit_ok (s : ℝ) (ω : Sample) (A : Finset Site) (C : Set Site) :
    Executes (period s ω A C) (circuit s ω A C) := (circuit_exists s ω A C).choose_spec

variable {f : Equiv.Perm (Deck A P)} {a b : Deck A P}

theorem Executes.continue_hit (h : Executes (period s ω A C) f)
    (k : Hit f (exits A P) a b) (e : View s ω A C p (val a)) : View s ω A C p (val b) := by
  induction k with
  | stop => exact e
  | @next z y hn _ ih =>
    apply ih
    rw [h z]
    cases z with
    | inl x => exact e.next
    | inr z => exact (hn (mem_exits.mpr ⟨z,rfl⟩)).elim

theorem Executes.trip (h : Executes (period s ω A C) f)
    (e : ∀ z, z ∈ P ↔ port s ω A C z) (x y : P) :
    exitAt f (exits A P) (.inr x) = some (.inr y) ↔
      Trip s ω A C x.val (mirror y.val) := by
  obtain ⟨z,hz⟩ := returns f (U := exits A P) (x := .inr x) (mem_exits.mpr ⟨x,rfl⟩)
  obtain ⟨w,rfl⟩ := mem_exits.mp hz.mem
  have fromPort : View s ω A C x.val (val (f (.inr x))) := by
    rw [h]
    exact period_port ((e _).mp x.property)
  have r : Trip s ω A C x.val (mirror w.val) := (h.continue_hit hz fromPort).2
  rw [exitAt,hz.tint_eq,Option.some.injEq,Sum.inr.injEq]
  constructor
  · rintro rfl
    exact r
  intro k
  have eq := r.unique ((e _).mp w.property).closed k ((e _).mp y.property).closed
  apply Subtype.ext
  simpa using congrArg mirror eq

theorem trip_exists (h : port s ω A C p) :
    ∃ q, port s ω A C q ∧ Trip s ω A C p (mirror q) := by
  let P := gates s ω A C
  let f := circuit s ω A C
  let x : P := ⟨p,mem_gates.mpr h⟩
  obtain ⟨z,hz⟩ := returns f (U := exits A P) (x := .inr x) (mem_exits.mpr ⟨x,rfl⟩)
  obtain ⟨y,rfl⟩ := mem_exits.mp hz.mem
  exact ⟨_,mem_gates.mp y.property,((circuit_ok s ω A C).trip (fun _ => mem_gates)
    x y).mp hz.tint_eq⟩

end Room
end Trace
end Toth
