module

public import Toth.Boost
public import Toth.Inlet

/-! The slab clocks needed to certify the specified trace. Repeated visits use one copy. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Trace
namespace Pace

open Real Function

def near (p : Point) := (Finset.univ : Finset Dir).image
  (fun d => ((p.2.1,leg p.1 d) : Key))

def scan (l : List Point) : Finset Key := l.toFinset.biUnion near

def along (s : ℝ) (p : Point) (l : List Point) : Set Sample :=
  {ω | Valid ω p ∧ (p :: l).IsChain (Hop s ω)}

variable {s : ℝ} {p q : Point} {l v : List Point} {ω ξ : Sample} {e : Edge}

theorem near_le (p : Point) : (near p).card ≤ 4 :=
  Finset.card_image_le.trans (by simp [Dir])

theorem scan_le (l : List Point) : (scan l).card ≤ 4*l.length := by
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (s := l.toFinset) (fun i _ => near_le i)).trans
  simp [mul_comm 4]
  exact l.toFinset_card_le

theorem near_mem (h : adjacent p.1 e) : (p.2.1,e) ∈ near p := by
  apply Finset.mem_image.mpr
  rcases h with h|h
  · exact ⟨(true,e.2),Finset.mem_univ _,by simp [leg,h]⟩
  exact ⟨(false,e.2),Finset.mem_univ _,by simp [leg,h,tip]⟩

theorem seen (m : p ∈ l) (h : adjacent p.1 e) : (p.2.1,e) ∈ scan l :=
  Finset.mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr m,near_mem h⟩

theorem read_valid (f : ∀ e, adjacent p.1 e → ω p.2.1 e = ξ p.2.1 e)
    (h : Valid ω p) : Valid ξ p := by
  intro t ht
  obtain ⟨i,j⟩ := h _ ht
  exact ⟨i,by unfold occurs at *; rwa [← f _ i]⟩

theorem read_hop (f : ∀ e, adjacent p.1 e → ω p.2.1 e = ξ p.2.1 e)
    (h : Valid ω p) (k : Hop s ω p q) : Hop s ξ p q := by
  have eq (t u : Tick) (ht : adjacent p.1 t.1) (hu : adjacent p.1 u.1) :
      (tickOrder (ξ p.2.1)).le t u ↔ (tickOrder (ω p.2.1)).le t u := by
    change key (ξ p.2.1) t ≤ key (ξ p.2.1) u ↔ key (ω p.2.1) t ≤ key (ω p.2.1) u
    unfold key
    rw [f _ ht,f _ hu]
  have a (t : Tick) : available ξ p t ↔ available ω p t := by
    refine and_congr_right fun j => and_congr ?_ ?_
    · unfold occurs; rw [f _ j]
    exact forall_congr' fun u => forall_congr' fun hu => not_congr (eq _ _ j (h u hu).1)
  refine ⟨k.1,?_⟩
  rcases k.2 with ⟨no,g⟩|⟨t,⟨i,j⟩,g⟩
  · exact .inl ⟨fun ⟨u,b⟩ => no ⟨_,(a u).mp b⟩,g⟩
  exact .inr ⟨t,⟨(a _).mpr i,fun u hu => (eq _ _ i.1 hu.1).mpr (j _ ((a _).mp hu))⟩,g⟩

theorem measurable_valid (p : Point) : MeasurableSet {ω | Valid ω p} := by
  refine (Measurable.forall fun t => Measurable.forall fun _ =>
    Measurable.and measurable_const ?_).setOf
  exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const
    ((measurable_pi_apply t.1).comp (measurable_pi_apply p.2.1)).fst)

theorem measurable_along (s : ℝ) (p : Point) (l : List Point) : MeasurableSet (along s p l) := by
  have h : Measurable fun ω => (p :: l).IsChain (Hop s ω) := by
    induction l generalizing p with
    | nil => simp
    | cons q l ih =>
      simp only [List.isChain_cons_cons]
      exact (measurable_hop s p q).and (ih q)
  exact (Measurable.and (measurableSet_setOfPred.mp (measurable_valid p)) h).setOf

theorem local_along (s : ℝ) (p : Point) (l : List Point) :
    Local (scan (p::l)) (along s p l) := by
  intro ω h ξ f
  have g : ∀ t ∈ p :: l, ∀ e, adjacent t.1 e → ω t.2.1 e = ξ t.2.1 e := by
    intro t ht e he
    exact f _ (seen ht he)
  clear f
  induction l generalizing p with
  | nil => exact ⟨read_valid (g _ (by simp)) h.1,List.isChain_singleton _⟩
  | cons q l ih =>
    obtain ⟨k,d⟩ := List.isChain_cons_cons.mp h.2
    have a := ih (p := q) ⟨k.valid,d⟩ (fun t ht => g _ (List.mem_cons_of_mem p ht))
    have b := g p (by simp)
    exact ⟨read_valid b h.1,List.isChain_cons_cons.mpr ⟨read_hop b h.1 k,a.2⟩⟩

theorem comparable (h : ω ∈ along s p l) (k : ω ∈ along s p v)
    (e : l.length ≤ v.length) : l <+: v := by
  induction l generalizing p v with
  | nil => simp
  | cons q l ih =>
    cases v with
    | nil => simp at e
    | cons r v =>
      obtain ⟨a,b⟩ := List.isChain_cons_cons.mp h.2
      obtain ⟨c,d⟩ := List.isChain_cons_cons.mp k.2
      obtain rfl := a.unique c
      obtain ⟨w,f⟩ := ih (p := q) (v := v) ⟨a.valid,b⟩ ⟨a.valid,d⟩ (by simpa using e)
      exact ⟨w,by simp [f]⟩


def live (p : Point) : Bool := p.2.2.isSome
def jumps (l : List Point) := (l.filter live).length
def laps (l : List Point) := (l.map charge).sum

def arrivals (ω : Sample) (i : Key) :=
  (Finset.range (ω i.1 i.2).1).biUnion fun j =>
    ({(i.2.1,i.1,some (i.2,j)),(tip i.2,i.1,some (i.2,j))} : Finset Point)

theorem arrival_le (ω : Sample) (i : Key) : (arrivals ω i).card ≤ 2*(ω i.1 i.2).1 := by
  apply Finset.card_biUnion_le.trans
  have h (j : ℕ) :
      ({(i.2.1,i.1,some (i.2,j)),(tip i.2,i.1,some (i.2,j))} : Finset Point).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by simp)
  exact (Finset.sum_le_sum (fun j _ => h j)).trans (by simp [mul_comm])

theorem validity (h : ω ∈ along s p l) (m : q ∈ l) : Valid ω q := by
  induction l generalizing p with
  | nil => simp at m
  | cons a l ih =>
    obtain ⟨k,e⟩ := List.isChain_cons_cons.mp h.2
    rcases List.mem_cons.mp m with rfl | t
    · exact k.valid
    exact ih (p := a) ⟨k.valid,e⟩ t

theorem twice (h : ω ∈ along s p l) (d : l.Nodup) :
    jumps l ≤ 2 * sumRings (scan (p :: l)) ω := by
  let F := scan (p :: l)
  have sb : (l.filter live).toFinset ⊆ F.biUnion (arrivals ω) := by
    intro t ht
    obtain ⟨k,e⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht)
    cases f : t.2.2 with
    | none => simp [live,f] at e
    | some z =>
      obtain ⟨i,j⟩ := validity h k z f
      refine Finset.mem_biUnion.mpr ⟨_,seen (List.mem_cons_of_mem p k) i,?_⟩
      refine Finset.mem_biUnion.mpr ⟨z.2,Finset.mem_range.mpr j,?_⟩
      rcases i with i|i
      · exact Finset.mem_insert.mpr (.inl (Prod.ext i (Prod.ext rfl f)))
      exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Prod.ext i (Prod.ext rfl f))))
  unfold jumps
  rw [← List.toFinset_card_of_nodup (d.filter live)]
  apply ((Finset.card_le_card sb).trans Finset.card_biUnion_le).trans
  exact (Finset.sum_le_sum (fun i _ => arrival_le ω i)).trans (by rw [← Finset.mul_sum]; rfl)

theorem slab (h : Hop s ω p q) :
    p.2.1 + 1 ≤ q.2.1 + (if live q then 1 else 0) + pieces s * charge q := by
  obtain ⟨i,k⟩ := h
  rcases k with ⟨_,rfl⟩ | ⟨t,_,rfl⟩
  · unfold charge live timeZero advance next
    split_ifs <;> simp_all
  simp [live,jump]

theorem pieces_bound (h : ω ∈ along s p l) (i : p.2.1 < pieces s) :
    l.length + p.2.1 ≤ jumps l + pieces s * (laps l + 1) := by
  induction l generalizing p with
  | nil => simpa [jumps,laps] using i.le
  | cons q l ih =>
    obtain ⟨k,e⟩ := List.isChain_cons_cons.mp h.2
    have iq : q.2.1 < pieces s := by
      rcases k.2 with ⟨_,rfl⟩|⟨_,_,rfl⟩
      · simp only [advance,next]
        have pos : 0 < pieces s := by unfold pieces; omega
        split <;> omega
      exact i
    have a := ih (p := q) ⟨k.valid,e⟩ iq
    have b := slab k
    have j : jumps (q::l) = jumps l + (if live q then 1 else 0) := by
      cases c : live q <;> simp [jumps,c]
    rw [j,List.length_cons,show laps (q::l) = charge q + laps l by simp [laps],
      Nat.add_assoc (charge q),Nat.mul_add]
    omega


end Pace
end Trace
end Toth
