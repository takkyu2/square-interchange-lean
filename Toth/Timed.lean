module

public import Toth.Reserved

/-! A bounded group of chosen walls can be retimed around frozen walls in one common order. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Account

open Slots Slots.Cuts MeasureTheory Wiring Records Records.Given
open scoped ENNReal

namespace Renewal

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

open Toth.Change
variable {c e : Layer} {F V : Finset Edge} {u t : Tick}
  {T : Finset U} {n N : ℕ} {a r : ℝ}

structure Timed (F V : Finset Edge) (a : ℝ) (c e : Layer) : Prop where
  counts : ∀ x, (e x).1 = (c x).1
  fixed : ∀ x ∉ F, c x = e x
  ends : ∀ t ∈ ticks F c, a ≤ (Slots.time e t:ℝ) ∧ (Slots.time e t:ℝ)+a ≤ 1
  order : ∀ t ∈ ticks F c, ∀ u ∈ ticks F c, Slots.time c t < Slots.time c u →
    (Slots.time e t:ℝ)+a ≤ Slots.time e u
  gap : ∀ t ∈ ticks F c, ∀ u ∈ ticks (V \ F) c, a ≤ |(Slots.time e t:ℝ)-Slots.time e u|

def timed (s : ℝ) (F V : Finset Edge) (a : ℝ) (ω ξ : Sample) :=
  ∀ i < pieces s, Timed F V a (ω i) (ξ i)

theorem post_timed {Z : ℕ → U → Set U}
    (z : ∀ i < pieces s, Rack a (names (ω i) (V \ F)) (names (ω i) F) (Z i))
    (k : ζ ∈ chart (post ω Z) F s) :
    timed s F V a ω (replace F ω ζ) := by
  intro i h
  have w (x) (l : x ∈ F) := reserved_iff.mp
    (show ζ i x ∈ post ω Z i x from k i (Finset.mem_range.mpr h) x l)
  have j (t) (l : t ∈ ticks F (ω i)) :
      Slots.time (replace F ω ζ i) t ∈ Z i (Slots.time (ω i) t) := by
    obtain ⟨g,b⟩ := mem_ticks.mp l
    simpa [replace,g,Slots.time] using (w _ g).2 t.2 b
  have covered (t) (l : t ∈ ticks F (ω i)) :
      Slots.time (ω i) t ∈ names (ω i) F := Finset.mem_image_of_mem _ l
  refine ⟨fun x => ?_,fun x g => by simp [replace,g],
    fun t l => (z i h).ends _ (covered _ l) _ (j _ l),
    fun t l u v b => (z i h).order _ (covered _ l) _ (covered _ v) b _ (j _ l) _ (j _ v),?_⟩
  · by_cases y : x ∈ F
    · simpa [replace,y] using (w _ y).1
    simp [replace,y]
  intro t l u v
  have p : Slots.time (replace F ω ζ i) u = Slots.time (ω i) u := by
    simp [replace,Slots.time,(Finset.mem_sdiff.mp (mem_ticks.mp v).1).2]
  rw [p]
  exact (z i h).gap _ (covered _ l) _ (j _ l) _ (Finset.mem_image_of_mem _ v)

theorem Timed.ticks_eq (h : Timed F V a c e) (D : Finset Edge) : ticks D c = ticks D e := by
  ext t
  simp only [mem_ticks,h.counts]

theorem Timed.same (h : Timed F V a c e) (g : 0 < a) (l : t ∈ ticks F c)
    (m : u ∈ ticks F c) :
    Slots.time c t < Slots.time c u → Slots.time e t < Slots.time e u := by
  intro k
  change (Slots.time e t:ℝ) < Slots.time e u
  exact lt_of_lt_of_le (lt_add_of_pos_right _ g) (h.order _ l _ m k)

theorem tick_subset (h : F ⊆ V) (c : Layer) : ticks F c ⊆ ticks V c := by
  intro t a
  exact mem_ticks.mpr ⟨h (mem_ticks.mp a).1,(mem_ticks.mp a).2⟩

theorem timed.sameWall (h : timed s F V a ω ξ) (g : 0 < a) (l : walls A ⊆ F)
    (j : Distinct ω) : SameWall s A ω ξ := by
  refine ⟨fun i k => (h _ k).ticks_eq _,?_⟩
  intro i u t w v b
  rcases lt_trichotomy (Slots.time (ω i) t) (Slots.time (ω i) v) with x|x|x
  · exact iff_of_true x.le ((h i u).same g (tick_subset l _ w) (tick_subset l _ b) x).le
  · simp [j i x]
  exact iff_of_false x.not_ge ((h i u).same g (tick_subset l _ b) (tick_subset l _ w) x).not_ge

theorem timed.gates_same (h : timed s F V a ω ξ) (s₁ : Finset Site) (C : Set Site) :
    gates s ω s₁ C = gates s ξ s₁ C := by
  ext p
  simp only [mem_gates,port,Trace.occurs]
  exact or_congr Iff.rfl (exists_congr fun i => exists_congr fun t =>
    and_congr_right fun m => by rw [(h i m).counts])

theorem Timed.gapped {X : Finset Edge} (h : Timed F V a c e)
    (u : X ⊆ V) (p : r ≤ a) (l : Function.Injective (Slots.time c))
    (w : Gapped (X \ F) r c) : Gapped X r e := by
  have either (t) (k : t ∈ ticks X c) :
      t ∈ ticks F c ∨ (t ∈ ticks (X \ F) c ∧ t ∈ ticks (V \ F) c ∧
        Slots.time e t = Slots.time c t) := by
    obtain ⟨j,m⟩ := mem_ticks.mp k
    by_cases y : t.1 ∈ F
    · exact .inl (mem_ticks.mpr ⟨y,m⟩)
    exact .inr ⟨mem_ticks.mpr ⟨Finset.mem_sdiff.mpr ⟨j,y⟩,m⟩,
      mem_ticks.mpr ⟨Finset.mem_sdiff.mpr ⟨u j,y⟩,m⟩,by rw [Slots.time,Slots.time,h.fixed _ y]⟩
  rw [Gapped,← h.ticks_eq]
  constructor
  · intro t k
    rcases either t k with y|⟨x,_,d⟩
    · exact ⟨p.trans (h.ends _ y).1,(add_le_add le_rfl p).trans (h.ends _ y).2⟩
    rw [d];exact w.1 _ x
  intro t m z k d
  rcases either t m with i|⟨f,y,ct⟩ <;> rcases either z k with j|⟨o,v,cz⟩
  · rcases lt_or_gt_of_ne (l.ne d) with q|q
    · linarith [h.order _ i _ j q,neg_le_abs ((Slots.time e t:ℝ)-Slots.time e z)]
    linarith [h.order _ j _ i q,le_abs_self ((Slots.time e t:ℝ)-Slots.time e z)]
  · exact p.trans (h.gap _ i _ v)
  · rw [abs_sub_comm];exact p.trans (h.gap _ j _ y)
  · rw [ct,cz];exact w.2 _ f _ o d


theorem names_le (h : Capped F n c) : (names c F).card ≤ F.card*n := by
  refine Finset.card_image_le.trans ((Finset.card_le_card h.subset).trans ?_)
  simp [roster]

structure Quota (s : ℝ) (F V : Finset Edge) (n : ℕ) (r a : ℝ) (ω : Sample) : Prop where
  edge : F ⊆ V
  count : ∀ i < pieces s, Capped V n (ω i)
  mesh : 4*(V.card*n:ℕ)*a ≤ 1
  fee : exp 1 ≤ r
  cap : (n:ℝ) ≤ r
  width : 1 ≤ r*((rate s:ℝ)*a)

theorem Quota.pos (h : Quota s F V n r a ω) : 0 < a :=
  pos_of_mul_pos_right (pos_of_mul_pos_right (zero_lt_one.trans_le h.width)
    ((exp_pos _).le.trans h.fee)) (by positivity)

theorem Quota.room (h : Quota s F V n r a ω) (hs : 0 < s) :
    ∃ S : Set Sample, MeasurableSet S ∧ 1 ≤ reserveFee s F n r * law s S ∧
      ∀ ζ ∈ S, timed s F V a ω (replace F ω ζ) := by
  have f (i) (l : i < pieces s) : Capped F n (ω i) := fun x w => h.count _ l x (h.edge w)
  have eq (i) (l : i < pieces s) : ∃ J,
      Rack a (names (ω i) (V \ F)) (names (ω i) F) J := by
    refine rack _ _ h.pos ?_ h.mesh
    have m : Capped (V \ F) n (ω i) := fun x w =>
      h.count _ l x (Finset.mem_sdiff.mp w).1
    refine (Nat.add_le_add (names_le m) (names_le (f _ l))).trans ?_
    rw [← Nat.add_mul,Finset.card_sdiff_add_card_eq_card h.edge]
  choose! Z z using eq
  exact ⟨chart (post ω Z) F s,chart_meas (fun _ l _ _ =>
    reserved_meas (fun _ _ => (z _ l).measurable _)),
    reserve_all hs h.fee h.cap h.width f z,fun _ t => post_timed z t⟩

end Renewal
end Account
end Room
end Trace
end Toth
