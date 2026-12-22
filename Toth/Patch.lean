module

public import Toth.Orbits
public import Toth.Routing

/-! Close all exterior ends of finitely many changing rows by a fixed matching. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Toth


namespace Readers

open Function Finset

variable {G V : Type*} [DecidableEq G] {F : Finset G} {P : (G → V) → Site → Site}
  {U : Finset Site}

structure Patch (P : (G → V) → Site → Site) (U : Finset Site) where
  S : Finset Site
  O : Finset Site
  coe : ∀ x, S.image (P x) = O
  closed : ∀ x, Intervals (P x) S
  inner : U ⊆ S
  output : U ⊆ O
  mate : ↥(O \ S) ≃ ↥(S \ O)

namespace Patch

theorem available [Fintype G] (d : Routing F P) (U : Finset Site) (x : G → V) :
    Nonempty (Patch P U) := by
  obtain ⟨D,hd⟩ := d.support x
  obtain ⟨S,hs,cl⟩ := intervals_exist (P x) (D ∪ U ∪ U.image (invFun (P x)))
  have he (y : G → V) (a : Site) (ha : a ∉ S) : P x a = P y a :=
    hd _ _ fun h => ha (hs (by simp [h]))
  refine ⟨S,S.image (P x),fun y => (same_image (d.bij x) (d.bij y) (he y)).symm,
    fun y => cl.transfer (d.bij x) (d.bij y) (he y),fun a ha => hs (by simp [ha]),?_,
    equivOfCardEq (card_sdiff_comm (card_image_of_injective S (d.bij x).1))⟩
  exact fun a ha => mem_image.mpr ⟨invFun (P x) a,hs (mem_union_right _
    (mem_image_of_mem _ ha)),invFun_eq ((d.bij x).2 _)⟩

variable (b : Patch P U) (d : Routing F P)

omit [DecidableEq G] in
section

def cuts := U ∪ (b.S \ b.O)

def link (a : Site) : Site :=
  if h : a ∈ b.O \ b.S then (b.mate ⟨a,h⟩).val else a

theorem inside {a : Site} (ha : a ∈ b.S) : b.link a = a := by simp [link,ha]

theorem outside {a : Site} (ho : a ∈ b.O) (ha : a ∉ b.S) :
    b.link a ∈ b.S \ b.O := by
  rw [link,dite_eq_left (mem_sdiff.mpr ⟨ho,ha⟩)]
  exact (b.mate _).property

theorem link_inj : Set.InjOn b.link b.O := by
  intro a ha c hc e
  by_cases h₁ : a ∈ b.S
  · rw [b.inside h₁] at e
    by_cases h₂ : c ∈ b.S
    · rwa [b.inside h₂] at e
    exact ((mem_sdiff.mp (b.outside hc h₂)).2 (e ▸ ha)).elim
  by_cases h₂ : c ∈ b.S
  · rw [b.inside h₂] at e
    exact ((mem_sdiff.mp (b.outside ha h₁)).2 (e.symm ▸ hc)).elim
  rw [link,link,dite_eq_left (mem_sdiff.mpr ⟨ha,h₁⟩),dite_eq_left (mem_sdiff.mpr ⟨hc,h₂⟩)] at e
  exact congrArg Subtype.val (b.mate.injective (Subtype.ext e))

theorem in_out (x : G → V) (u : b.S) : P x u ∈ b.O := by
  rw [← b.coe x]
  exact mem_image_of_mem _ u.property

def rewire (x : G → V) (u : b.S) : b.S :=
  ⟨b.link (P x u), by
    by_cases h : P x u ∈ b.S
    · rwa [b.inside h]
    exact (mem_sdiff.mp (b.outside (b.in_out x u) h)).1⟩

theorem rewire_inj (x : G → V) (hi : Injective (P x)) : Injective (b.rewire x) :=
  fun u v e => Subtype.ext (hi (b.link_inj (b.in_out x u) (b.in_out x v)
    (congrArg Subtype.val e)))

def inlet (a : b.cuts) : b.S := ⟨a, (union_subset b.inner sdiff_subset) a.property⟩

def signal (x : G → V) (u : b.S) : Option ↥b.cuts :=
  if h : (b.rewire x u).val ∈ b.cuts then some ⟨_,h⟩ else none

def follow (x : G → V) (u : b.S) : Option ↥b.S :=
  if (b.rewire x u).val ∈ b.cuts then none else some (b.rewire x u)

theorem continues {x : G → V} {u v : b.S} (he : b.follow x u = some v) :
    P x u = v.val ∧ v.val ∉ U := by
  unfold follow at he
  split at he
  · contradiction
  next hn =>
    obtain rfl := Option.some.inj he
    refine ⟨?_,fun hv => hn (mem_union_left _ hv)⟩
    by_cases hm : P x u ∈ b.S
    · exact (b.inside hm).symm
    exact (hn (mem_union_right U (b.outside (b.in_out x u) hm))).elim

end

def circuit : Circuit G V ↥b.cuts ↥b.S (Option ↥b.cuts) where
  start := b.inlet
  separate _ _ h := Subtype.ext (congrArg (fun u : b.S => u.val) h)
  gates x u := d.read x u
  pair x i := univ.filter fun u : b.S => i ∈ d.read x u
  ports x i := by
    obtain ⟨K,hK,hp⟩ := d.ports x i
    let E := univ.filter fun u : b.S => i ∈ d.read x u
    have hm : E.image Subtype.val ⊆ K := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact hp _ (mem_filter.mp hu).2
    exact (card_image_of_injective E Subtype.val_injective) ▸ ((Finset.card_le_card hm).trans hK)
  cover _ u _ hi := mem_filter.mpr ⟨mem_univ _,hi⟩
  signal := b.signal
  step := b.follow
  localize x u i hi v := by
    obtain ⟨hr,he⟩ := d.fixed x u i hi v
    have eq : b.rewire (update x i v) u = b.rewire x u :=
      Subtype.ext (congrArg b.link he)
    simp only [hr,signal,follow,eq,and_self]
  origin x u a := by
    unfold follow
    split
    · simp
    next hn => exact fun e => hn ((Option.some.inj e).symm ▸
      (show (b.inlet a).val ∈ b.cuts from a.property))
  incoming x u v w hu hv := by
    apply b.rewire_inj x (d.bij x).1
    unfold follow at hu hv
    split at hu
    · contradiction
    split at hv
    · contradiction
    exact Option.some.inj (hu.trans hv.symm)

theorem complete : (b.circuit d).Closed := by
  constructor
  · intro x u hu
    change b.follow x u = none at hu
    change ∃ i, b.signal x u = some i
    unfold follow at hu
    split at hu
    next h => exact ⟨_,dite_eq_left h⟩
    contradiction
  · intro x u v i _ _ hu hv
    apply b.rewire_inj x (d.bij x).1
    change b.signal x u = some i at hu
    change b.signal x v = some i at hv
    unfold signal at hu hv
    split at hu
    · split at hv
      · exact Subtype.ext (congrArg (fun i : b.cuts => i.val) (Option.some.inj (hu.trans hv.symm)))
      contradiction
    contradiction

theorem visit {x : G → V} {a : b.cuts} {u : b.S} (h : (b.circuit d).Visit x a u) :
    Flow (P x) U a (P x u) := by
  induction h with
  | source => exact ⟨.refl ..,fun _ _ h => h⟩
  | @next u v _ he ih =>
    obtain ⟨e,hv⟩ := b.continues he
    rw [e] at ih
    exact ⟨ih.reached.trans (.step ..),fun z hz hr =>
      (ih.before z hz hr).after (fun eq => hv (eq ▸ hz))⟩

theorem destination (x : G → V) (a : b.cuts) :
    ∃ y, Flow (P x) U a y ∧ (y ∈ b.S → y ∈ U) ∧
      (∀ D : Finset Site, D ⊆ U → (((b.complete d).dest x a).val ∈ D ↔ y ∈ D)) := by
  obtain ⟨u,_,hu,_,hs⟩ := ((b.complete d).exists x a).choose_spec
  have hsig : b.signal x u = some ((b.complete d).dest x a) := hs
  unfold signal at hsig
  split at hsig
  · next hcut =>
      have eq : ((b.complete d).dest x a).val = b.link (P x u) :=
        congrArg (fun i : b.cuts => i.val) (Option.some.inj hsig.symm)
      refine ⟨_,b.visit d hu,fun h => ?_,fun D hD => ?_⟩
      · have hm : b.link (P x u) ∈ b.cuts := hcut
        rw [b.inside h] at hm
        exact (mem_union.mp hm).resolve_right fun e => (mem_sdiff.mp e).2 (b.in_out x u)
      · rw [eq]
        by_cases h : P x u ∈ b.S
        · rw [b.inside h]
        exact iff_of_false (fun hd => (mem_sdiff.mp (b.outside (b.in_out x u) h)).2
          (b.output (hD hd))) (fun hd => h (b.inner (hD hd)))
  contradiction

omit [DecidableEq G] in
theorem inlet_info (x : G → V) (a : b.cuts) : a.val ∈ b.S ∧ (a.val ∉ U → a.val ∉ b.S.image (P x)) :=
  ⟨(b.inlet a).property,fun h => by
    rw [b.coe]
    exact (mem_sdiff.mp ((mem_union.mp a.property).resolve_left h)).2⟩

open Circuit
variable {A B : Finset Site} (c : Patch P (A ∪ B))

def color (i : c.cuts) : Group3 :=
  if i.val ∈ A then .first else if i.val ∈ B then .second else .outer

omit [DecidableEq G] in
theorem size (x : G → V) (hi : Injective (P x)) (h : OrderPair (P x) A B) :
    3 ≤ Fintype.card ↥c.cuts := by
  obtain ⟨a,ha⟩ := h.present
  obtain ⟨z,hz,_⟩ := h.later ha
  have ha' := mem_union_left B ha
  have hz' := mem_union_right A hz
  have he := (h.first.live a ha).not_closed hi (c.inner ha')
  rw [c.coe x] at he
  obtain ⟨w,hw,hn⟩ := Finset.not_subset.mp he
  have h₁ : a ≠ z := fun e => disjoint_left.mp h.disjoint (e ▸ ha) hz
  have h₂ : a ≠ w := fun e => hn (e ▸ c.output ha')
  have h₃ : z ≠ w := fun e => hn (e ▸ c.output hz')
  have le : ({a,z,w} : Finset Site) ⊆ c.cuts := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_union_left _ ha',mem_union_left _ hz',
      mem_union_right _ (mem_sdiff.mpr ⟨hw,hn⟩)⟩
  rw [Fintype.card_coe]
  simpa [h₁,h₂,h₃] using Finset.card_le_card le

theorem forward {x : G → V} (h : OrderPair (P x) A B) (i : c.cuts) :
    (c.color i).next = c.color ((c.complete d).dest x i) := by
  obtain ⟨y,hf,hy,hd⟩ := c.destination d x i
  obtain ⟨hx,hi⟩ := c.inlet_info x i
  obtain ⟨a,b',o⟩ := h.flow (c.closed x) c.inner hx hi hy hf
  have ea := hd A subset_union_left
  have eb := hd B subset_union_right
  by_cases ha : i.val ∈ A
  · have hna : y ∈ A → y ∈ B → False := fun h' => disjoint_left.mp h.disjoint h'
    simp [color,ha,ea,eb,a ha,show y ∉ A from fun e => hna e (a ha),Group3.next]
  by_cases hb : i.val ∈ B
  · have hz := not_or.mp (mt mem_union.mpr (b' hb))
    simp [color,ha,hb,ea,eb,hz.1,hz.2,Group3.next]
  have hz := o (mt mem_union.mp (not_or.mpr ⟨ha,hb⟩))
  simp [color,ha,hb,ea,hz,Group3.next]

theorem backward {x : G → V} (h : OrderPair (P x) B A) (i : c.cuts) :
    (c.color ((c.complete d).dest x i)).next = c.color i := by
  obtain ⟨y,hf,hy,hd⟩ := c.destination d x i
  obtain ⟨hx,hi⟩ := c.inlet_info x i
  have hm : B ∪ A = A ∪ B := union_comm _ _
  obtain ⟨b',a,o⟩ := h.flow (c.closed x) (hm.symm ▸ c.inner) hx
    (fun hn => hi (by rwa [hm] at hn)) (fun e => hm.symm ▸ hy e) hf.swap
  have ea := hd A subset_union_left
  have eb := hd B subset_union_right
  by_cases ha : i.val ∈ A
  · have hz := not_or.mp (mt mem_union.mpr (a ha))
    simp [color,ha,ea,eb,hz.1,hz.2,Group3.next]
  by_cases hb : i.val ∈ B
  · simp [color,ha,hb,ea,b' hb,Group3.next]
  have hz := o (mt mem_union.mp (not_or.mpr ⟨hb,ha⟩))
  simp [color,ha,hb,ea,eb,hz,show y ∉ A from disjoint_left.mp h.disjoint hz,Group3.next]


end Patch

section

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω)

theorem Law.prob_nonneg (E : Ω → Prop) : 0 ≤ μ.prob E :=
  μ.nonneg_E fun _ => by split <;> simp

theorem Law.prob_mono {E D : Ω → Prop} (h : ∀ x, E x → D x) : μ.prob E ≤ μ.prob D := by
  apply μ.mono
  intro x
  by_cases he : E x
  · simp [he,h x he]
  simp [he]
  split <;> simp

end

open Circuit

/-- An exterior estimate uniform in the number of resampled switches. -/
theorem Routing.opposite [Fintype G] [Fintype V] (d : Routing F P) (p : G → Law V)
    (A B : Finset Site) :
    4 * (joint p).prob (fun x => OrderPair (P x) A B) *
      (joint p).prob (fun x => OrderPair (P x) B A) ≤
      9 * (joint p).prob (fun x => ¬ (OrderPair (P x) A B ∨ OrderPair (P x) B A)) := by
  by_cases h : ∃ x, OrderPair (P x) A B
  · obtain ⟨x,h⟩ := h
    obtain ⟨c⟩ := Patch.available d (A ∪ B) x
    have hs := c.size x (d.bij x).1 h
    let Z (y : G → V) := sign c.color ((c.complete d).dest y)
    have plus (y) (hy : OrderPair (P y) A B) : Z y = 1 := by
      exact ite_eq_left (c.forward d hy)
    have minus (y) (hy : OrderPair (P y) B A) : Z y = -1 := by
      have e := c.backward d hy
      obtain ⟨a,ha⟩ := h.present
      let i : c.cuts := ⟨a,mem_union_left _ (mem_union_left B ha)⟩
      have hn : ¬ ∀ j, (c.color j).next = c.color ((c.complete d).dest y j) := by
        intro he
        have ea := e i
        rw [← he] at ea
        cases eq : c.color i <;> simp [eq,Group3.next] at ea
      unfold Z sign
      rw [ite_eq_right hn,ite_eq_left e]
    obtain ⟨hl,hu⟩ := (c.complete d).orientation c.color p hs
    refine le_trans ?_ ((hl.trans hu).trans ?_)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left ((joint p).prob_mono plus) (by norm_num))
        ((joint p).prob_mono minus) ((joint p).prob_nonneg _) (mul_nonneg (by norm_num)
          ((joint p).prob_nonneg _))
    · refine mul_le_mul_of_nonneg_left ((joint p).prob_mono ?_) (by norm_num)
      intro y hz he
      change Z y = 0 at hz
      rcases he with h₁|h₂
      · norm_num [plus y h₁] at hz
      norm_num [minus y h₂] at hz
  have ez : (joint p).prob (fun x => OrderPair (P x) A B) = 0 := by
    simp [Law.prob,not_exists.mp h]
  rw [ez,mul_zero,zero_mul]
  exact mul_nonneg (by norm_num) ((joint p).prob_nonneg _)

end Readers
end Toth
