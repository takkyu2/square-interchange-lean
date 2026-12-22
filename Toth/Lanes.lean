module

public import Toth.Aperture

/-! Recovery of a straight crossing of the same width from a side exit, using the last departure. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter

namespace Toth
namespace Trace

namespace Dial


open Grid

abbrev Choice := Dir × Bool

def level (c : Choice) (n : ℕ) : ℤ := if c.2 then (n:ℤ) else 0

def baseLine (c : Choice) (n : ℕ) := line 2 n (c.1,if c.2 then 1 else 0)

def region (c : Choice) (n : ℕ) := above c.1 (level c n) ∩ (square (2*n+1) : Set Site)

def fullTest (c : Choice) (n l : ℕ) (_ : Edge) (L : Logbook) :=
  ∃ y j v, L = (y,j)::v ∧ y ∈ region c n ∧ level c n + n ≤ coord c.1 y ∧ cost L ≤ l

def lane (s : ℝ) (c : Choice) (n l : ℕ) :=
  number s (forwardEdges (baseLine c n) c.1) (region c n) ∅ (fullTest c n l)

def straight (s : ℝ) (ω : Sample) (c : Choice) (n l : ℕ) (x : Site) (k : Index) :=
  Active s ω x c.1 k ∧ ∃ y i, Track s ω (region c n) (landing x c.1 k) y i ∧
    level c n + n ≤ coord c.1 y.1 ∧ i ≤ l

def starts (s : ℝ) (ω : Sample) (c : Choice) (n l : ℕ) :=
  (baseLine c n).sigma fun x => (ports s ω x c.1).filter (straight s ω c n l x)

variable {s : ℝ} {ω : Sample} {d : Dir} {c : Choice} {r : ℤ} {U : Set Site} {p q : Point}
    {n i l t : ℕ} {g : Pin} {k : Index} {x : Site}

theorem on_line (h : x ∈ baseLine c n) :
    coord c.1 x = level c n ∧ x ∈ square (2*n) := by
  have e := line_coord h
  refine ⟨by simpa [level,ite_mul] using e,?_⟩
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  rw [Finset.mem_Icc] at hz
  rcases c with ⟨⟨_|_,_|_⟩,_|_⟩ <;> simp [square,wall] <;> omega

theorem move_inside (h : x ∈ baseLine c n) : move x c.1 ∈ region c n := by
  have e := (on_line h).2
  refine ⟨by simp [above,coord_move,(on_line h).1],?_⟩
  simp only [Finset.mem_coe,square,Finset.mem_product,Finset.mem_Icc] at e ⊢
  rcases c with ⟨⟨_|_,_|_⟩,b⟩ <;> simp [move,step] <;> omega

theorem on_gate (h : x ∈ baseLine c n) (k : Index) :
    door (region c n) (leg x c.1) ∧ entry (region c n) (here x c.1 k) = landing x c.1 k := by
  have hx : x ∉ region c n := fun g => (on_line h).1.not_gt g.1
  have hm := move_inside h
  rcases c with ⟨⟨_|_,a⟩,b⟩ <;> simp [leg,move] at hm ⊢ <;>
    simp [door,src,dst,entry,here,landing,leg,tip,move,hm,hx]

theorem straight.accept {c : Choice} (h : straight s ω c n l x k) (hx : x ∈ baseLine c n) :
    accepts (real ω) s (region c n) ∅ (here x c.1 k) (fullTest c n l) := by
  obtain ⟨hd,he⟩ := on_gate hx k
  obtain ⟨ha,y,i,ht,hb,hf⟩ := h
  have hm : (landing x c.1 k).1 ∈ region c n := move_inside hx
  obtain ⟨L,hl,rfl⟩ := track_log ht he hm
  obtain ⟨M,e⟩ := hl.shape
  exact ⟨hd,ha.2,(y,L),hl,y.1,charge y,M,e,ht.end_mem hm,hb,hf⟩

theorem straight_of_accept (hi : k.1 < pieces s) (hx : x ∈ baseLine c n)
    (e : accepts (real ω) s (region c n) ∅ (here x c.1 k) (fullTest c n l)) :
    straight s ω c n l x k := by
  obtain ⟨_,h,z,hz,y,j,v,hy,hm,he,hc⟩ := e
  obtain ⟨M,hM⟩ := hz.shape
  have eq : z.1.1 = y := congrArg Prod.fst (List.cons.inj (hM.symm.trans hy)).1
  subst y
  have ht := hz.track hm
  rw [(on_gate hx k).2] at ht
  exact ⟨⟨hi,h⟩,_,_,ht,he,hc⟩

theorem straight.quick (h : straight s ω c n l x k) (hx : x ∈ baseLine c n) :
    Quick s ω x c.1 n l k := by
  obtain ⟨ha,y,i,ht,hb,hf⟩ := h
  rw [Quick,(on_line hx).1]
  exact ⟨ha,y,i,ht.weaken inter_subset_left,hb,hf⟩

@[simp] theorem mem_starts {z : (_ : Site) × Index} :
    z ∈ starts s ω c n l ↔ z.1 ∈ baseLine c n ∧ straight s ω c n l z.1 z.2 := by
  rw [starts,Finset.mem_sigma,Finset.mem_filter,mem_ports]
  exact and_congr Iff.rfl ⟨And.right,fun h => ⟨h.1,h⟩⟩

theorem starts_count (s : ℝ) (ω : Sample) (c : Choice) (n l : ℕ) :
    lane s c n l ω = ((starts s ω c n l).card:ℝ) := by
  let H := fun z : (_ : Site) × Index => here z.1 c.1 z.2
  have eq : accepted s (forwardEdges (baseLine c n) c.1) (region c n) ∅ (fullTest c n l) ω =
      (starts s ω c n l).image H := by
    ext g
    rw [accepted,Finset.mem_filter,mem_pins,Finset.mem_image]
    constructor
    · rintro ⟨⟨hi,hf,_⟩,e⟩
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hf
      let k : Index := (g.1,g.2.2)
      have h : here x c.1 k = g := Prod.ext rfl (Prod.ext he rfl)
      exact ⟨⟨x,k⟩,mem_starts.mpr ⟨hx,straight_of_accept hi hx (by rw [h]; exact e)⟩,h⟩
    rintro ⟨⟨x,k⟩,h,rfl⟩
    obtain ⟨hx,hk⟩ := mem_starts.mp h
    exact ⟨⟨hk.1.1,Finset.mem_image.mpr ⟨x,hx,rfl⟩,hk.1.2⟩,hk.accept hx⟩
  rw [lane,number,eq,Finset.card_image_of_injective]
  rintro ⟨x,k⟩ ⟨y,j⟩ h
  obtain ⟨rfl,rfl⟩ := here_inj c.1 (x := x) (y := y) (k := k) (j := j) h
  rfl

theorem lane_concentrated (s : ℝ) (c : Choice) (n l : ℕ) :
    Concentrated (law s) (lane s c n l) := bounded_sources ..

theorem lane_bound (s : ℝ) (c : Choice) (n l : ℕ) (ω : Sample) :
    lane s c n l ω ≤ ∑ x ∈ baseLine c n, tally s x c.1 n l ω := by
  rw [starts_count,starts,Finset.card_sigma,Nat.cast_sum]
  refine Finset.sum_le_sum fun x hx => Nat.cast_le.mpr (Finset.card_le_card fun k hk =>
    mem_fast.mpr ?_)
  exact (Finset.mem_filter.mp hk).2.quick hx

theorem lane_mean (s : ℝ) (c : Choice) (hn : 0 < n) (l : ℕ) :
    (∫ ω, lane s c n l ω ∂law s) ≤ 5 * conductance s n := by
  have h := integral_mono (lane_concentrated s c n l).finite
    (integrable_finsetSum (baseLine c n) (fun x _ => integrable_count s x c.1 n))
    (fun ω => (lane_bound s c n l ω).trans (Finset.sum_le_sum fun _ _ => tally_le ..))
  rw [strip_mean,baseLine,line_card] at h
  push_cast at h
  rw [conductance,← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (by
    have : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith) (flux_nonneg ..))


theorem depart_bounded (h : Track s ω U p q l) (hp : p.1 ∈ U)
    (a : coord d p.1 ≤ r) (b : r < coord d q.1) :
    ∃ x ∈ U, coord d x = r ∧ ∃ k : Index, Active s ω x d k ∧
      ∃ i j, Track s ω U p (landing x d k) i ∧
        Track s ω (above d r ∩ U) (landing x d k) q j ∧ i+j = l := by
  induction h with
  | nil => exact (b.not_ge a).elim
  | @snoc u v i h e f ih =>
    rcases le_or_gt (coord d u.1) r with hy|hy
    · obtain ⟨he,k,hk,rfl⟩ := e.cross hy b
      exact ⟨u.1,h.end_mem hp,he,k,hk,_,0,.snoc h e f,.nil,rfl⟩
    obtain ⟨x,hx,he,k,hk,m,n,hr,ht,eq⟩ := ih hy
    exact ⟨x,hx,he,k,hk,m,_,hr,.snoc ht e ⟨b,f⟩,by omega⟩

theorem initial_inside (h : x ∈ apron d n) (hn : 2 ≤ n) : move x d ∈ square n := by
  obtain ⟨e,hx⟩ := apron_proj h
  simp only [square,Finset.mem_product,Finset.mem_Icc] at hx ⊢
  rcases d with ⟨_|_,_|_⟩ <;> simp [move,step,coord,axis] at e ⊢ <;> omega

theorem rect_sub (d : Dir) (n : ℕ) : rectangle d n ⊆ region (d,false) n :=
  fun _ h => ⟨h.1,square_mono (Nat.le_succ _) h.2.2⟩

theorem exit_lane (hn : 2 ≤ n)
    (h : g ∈ accepted s (forwardEdges (apron d n) d) (rectangle d n) ∅
      (rightOrSide d n l) ω) :
    ∃ c : Choice, ∃ a ∈ starts s ω c n l, ∃ i, Track s ω (rectangle d n)
      (entry (rectangle d n) g) (landing a.1 c.1 a.2) i := by
  obtain ⟨hp,hd,ha,z,hz,y,j,v,hy,hout,hpos,hc⟩ := Finset.mem_filter.mp h
  obtain ⟨hi,he,_⟩ := mem_pins.mp hp
  obtain ⟨x,hx,hg⟩ := Finset.mem_image.mp he
  let k : Index := (g.1,g.2.2)
  have he' := (apron_gate hx hn k).2
  rw [show here x d k = g from Prod.ext rfl (Prod.ext hg rfl)] at he'
  have hs : Active s ω x d k := ⟨hi,by unfold k; rw [hg]; exact ha⟩
  obtain ⟨w,hw⟩ := hz.shape
  have eq : z.1.1 = y := congrArg Prod.fst (List.cons.inj (hw.symm.trans hy)).1
  subst y
  cases hz with
  | refl => exact (hout hd.2).elim
  | @tail u z h e =>
    have htr := history.track h e.1.1
    by_cases ho : z.1.1 ∈ square (2*n)
    · have right : (n:ℤ) ≤ coord d z.1.1 := not_lt.mp fun hlt => hout ⟨hpos,hlt,ho⟩
      have hb : x ∈ baseLine (d,false) n :=
        mem_line (square_mono (by omega) (apron_proj hx).2) (by simpa using (apron_proj hx).1)
      have hm : z.1.1 ∈ region (d,false) n := ⟨hpos,square_mono (Nat.le_succ _) ho⟩
      have heq : cost z.2 = cost u.2 + charge z.1 := by
        rw [e.2.2,cost,List.map_cons,List.sum_cons,add_comm]; rfl
      refine ⟨(d,false),⟨x,k⟩,mem_starts.mpr ⟨hb,hs,z.1,cost z.2,?_,?_,hc⟩,0,?_⟩
      · rw [heq,← he']
        exact .snoc (htr.weaken (rect_sub ..)) e.2.1 hm
      · simpa [level] using right
      rw [he']; exact .nil
    obtain ⟨f,hf⟩ := coord_out ho
    have a := step_proj e.2.1 f
    have hm : coord f (entry (rectangle d n) g).1 ≤ n := by
      rw [he']; exact coord_mem (initial_inside hx hn) f
    obtain ⟨x',hx',ht,k',hk',i,j,ha',hb',hc'⟩ := depart_bounded htr hd.2 hm
      (by omega : (n:ℤ) < coord f u.1.1)
    have hb : x' ∈ baseLine (f,true) n := mem_line hx'.2.2 (by simpa using ht)
    have hm' : above f (n:ℤ) ∩ rectangle d n ⊆ region (f,true) n :=
      fun _ h => ⟨h.1,square_mono (Nat.le_succ _) h.2.2.2⟩
    refine ⟨(f,true),⟨x',k'⟩,mem_starts.mpr ⟨hb,hk',u.1,j,hb'.weaken hm',?_,?_⟩,i,ha'⟩
    · change (n:ℤ) + n ≤ coord f u.1.1
      omega
    rw [e.2.2,cost,List.map_cons,List.sum_cons] at hc
    unfold cost at hc'
    omega


theorem charge_lanes (s : ℝ) (ω : Sample) (d : Dir) (hn : 2 ≤ n) (l : ℕ) :
    paid s d n l ω ≤ ∑ c : Choice, lane s c n l ω := by
  let A := accepted s (forwardEdges (apron d n) d) (rectangle d n) ∅ (rightOrSide d n l) ω
  let D := Finset.univ.sigma fun c : Choice => starts s ω c n l
  have aux (g : A) := exit_lane hn g.property
  choose c z hz i hi using aux
  let f : A → D := fun g => ⟨⟨c g,z g⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hz g⟩⟩
  have hg (g : A) : Inlet s ω (rectangle d n) (entry (rectangle d n) g.val) :=
    inlet (Finset.mem_filter.mp g.prop).2
  have inj : Injective f := by
    intro a b e
    let arrive (u : D) := landing u.val.2.1 u.val.1.1 u.val.2.2
    have he : landing (z a).1 (c a).1 (z a).2 = landing (z b).1 (c b).1 (z b).2 :=
      congrArg arrive e
    have t := hi a
    rw [he] at t
    exact Subtype.ext (entry_inj _ (t.recover (hg a) (hi b) (hg b)).1)
  have h : A.card ≤ D.card := by simpa using Fintype.card_le_of_injective _ inj
  rw [show (∑ c : Choice, lane s c n l ω) = (D.card:ℝ) by
    simp [D,starts_count,Finset.card_sigma]]
  exact Nat.cast_le.mpr h

theorem lane_lower (s : ℝ) (hn : 2 ≤ n) (l : ℕ) :
    n * fastFlux s n l ≤ ∑ c : Choice, ∫ ω, lane s c n l ω ∂law s := by
  rw [← integral_finsetSum _ (fun c _ => (lane_concentrated s c n l).finite)]
  exact (paid_lower s Frame.east hn l).trans
    (integral_mono (paid_concentrated ..).finite (integrable_finsetSum _
      (fun c _ => (lane_concentrated s c n l).finite)) (fun ω => charge_lanes s ω _ hn l))


end Dial
end Trace
end Toth
