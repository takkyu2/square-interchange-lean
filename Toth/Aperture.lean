module

public import Toth.Flight

/-! A finite rectangle for the fast crossing comparison. First side exits are counted as successes. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter

namespace Toth
namespace Trace

namespace Dial


open Grid

def rectangle (d : Dir) (n : ℕ) : Set Site :=
  {x | 0 < coord d x ∧ coord d x < n ∧ x ∈ square (2*n)}

def apron (d : Dir) (n : ℕ) := line 1 n (d,0)

def rightOrSide (d : Dir) (n l : ℕ) (_ : Edge) (L : Logbook) :=
  ∃ y j v, L = (y,j)::v ∧ y ∉ rectangle d n ∧ 0 < coord d y ∧ cost L ≤ l

def paid (s : ℝ) (d : Dir) (n l : ℕ) :=
  number s (forwardEdges (apron d n) d) (rectangle d n) ∅ (rightOrSide d n l)

variable {s : ℝ} {ω : Sample} {d : Dir} {r : ℤ} {U : Set Site} {p q : Point}
    {n i l t : ℕ} {g : Pin} {k : Index} {x : Site}

theorem apron_proj (h : x ∈ apron d n) : coord d x = 0 ∧ x ∈ square n := by
  have he := line_coord h
  refine ⟨by simpa using he,?_⟩
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  simp only [Nat.one_mul,Finset.mem_Icc] at hz
  rcases d with ⟨_|_,_|_⟩ <;> simp [square,wall] <;> omega

theorem apron_move (h : x ∈ apron d n) (hn : 2 ≤ n) : move x d ∈ rectangle d n := by
  obtain ⟨e,hx⟩ := apron_proj h
  refine ⟨by simp [coord_move,e],by rw [coord_move,e]; omega,?_⟩
  simp only [square,Finset.mem_product,Finset.mem_Icc] at hx ⊢
  rcases d with ⟨_|_,_|_⟩ <;> simp [move,step] <;> omega

theorem apron_gate (h : x ∈ apron d n) (hn : 2 ≤ n) (k : Index) :
    door (rectangle d n) (leg x d) ∧
    entry (rectangle d n) (here x d k) = landing x d k := by
  have hx : x ∉ rectangle d n := fun g => (apron_proj h).1.not_gt g.1
  have hm := apron_move h hn
  rcases d with ⟨_|_,a⟩ <;> simp [leg,move] at hm ⊢ <;>
    simp [door,src,dst,entry,here,landing,leg,tip,move,hm,hx]

theorem first_exit (h : Track s ω (above d r) p q t)
    (hp : p.1 ∈ U) (start : entry U g = p) (hq : q.1 ∉ U) :
    ∃ z : Point × Logbook, history (real ω) s U ∅ g z ∧ z.1.1 ∉ U ∧
      r < coord d z.1.1 ∧ cost z.2 ≤ t := by
  have aux : Track s ω U p q t ∨ ∃ z : Point × Logbook, history (real ω) s U ∅ g z ∧
      z.1.1 ∉ U ∧ r < coord d z.1.1 ∧ cost z.2 ≤ t := by
    clear hq
    induction h with
    | nil => exact .inl .nil
    | @snoc a b i h e hm ih =>
      rcases ih with ih|⟨z,hz,hn,hd,hc⟩
      · by_cases hb : b.1 ∈ U
        · exact .inl (.snoc ih e hb)
        obtain ⟨L,hL,hc⟩ := track_log ih start hp
        refine .inr ⟨(b,letter b :: L),.tail hL ⟨⟨ih.end_mem hp,fun _ => notMem_empty _⟩,
          e,rfl⟩,hb,hm,?_⟩
        change cost (letter b :: L) ≤ _
        rw [← hc,cost,List.map_cons,List.sum_cons,add_comm]
        exact le_rfl
      exact .inr ⟨z,hz,hn,hd,hc.trans (Nat.le_add_right _ _)⟩
  exact aux.resolve_left fun h => hq (h.end_mem hp)

theorem quick_paid (hn : 2 ≤ n) (h : x ∈ apron d n) (ha : Quick s ω x d n l k) :
    here x d k ∈ accepted s (forwardEdges (apron d n) d) (rectangle d n) ∅
      (rightOrSide d n l) ω := by
  obtain ⟨hd,he⟩ := apron_gate h hn k
  obtain ⟨e,_⟩ := apron_proj h
  obtain ⟨a,y,i,tr,hb,hi⟩ := ha
  rw [e] at tr hb
  have hy : y.1 ∉ rectangle d n := fun h => by have := h.2.1; omega
  obtain ⟨z,hz,hu,hy,hc⟩ := first_exit tr (apron_move h hn) he hy
  obtain ⟨L,hL⟩ := hz.shape
  exact Finset.mem_filter.mpr ⟨mem_pins.mpr ⟨a.1,Finset.mem_image.mpr ⟨_,h,rfl⟩,a.2⟩,
    hd,a.2,z,hz,_,_,_,hL,hu,hy,hc.trans hi⟩

theorem paid_concentrated (s : ℝ) (d : Dir) (n l : ℕ) :
    Concentrated (law s) (paid s d n l) := bounded_sources ..

theorem fast_le_paid (s : ℝ) (d : Dir) (hn : 2 ≤ n) (l : ℕ) (ω : Sample) :
    (∑ x ∈ apron d n, tally s x d n l ω) ≤ paid s d n l ω := by
  let A := (apron d n).sigma (fun x => fast s ω x d n l)
  rw [show (∑ x ∈ apron d n, tally s x d n l ω) = (A.card:ℝ) by
    simp [A,Finset.card_sigma,tally]]
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn (fun z => here z.1 d z.2) ?_ ?_
  · rintro ⟨x,k⟩ h
    obtain ⟨e,hk⟩ := Finset.mem_sigma.mp h
    exact quick_paid hn e (mem_fast.mp hk)
  rintro ⟨x,k⟩ _ ⟨y,j⟩ _ he
  obtain ⟨rfl,rfl⟩ := here_inj d (x := x) (k := k) (y := y) (j := j) he
  rfl

theorem paid_lower (s : ℝ) (d : Dir) (hn : 2 ≤ n) (l : ℕ) :
    n * fastFlux s n l ≤ ∫ ω, paid s d n l ω ∂law s := by
  have h := integral_mono (integrable_finsetSum (apron d n)
    (fun x _ => integrable_tally s x d n l)) (paid_concentrated s d n l).finite
      (fast_le_paid s d hn l)
  rw [strip_time_mean,apron,line_card] at h
  exact le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega)) (fastFlux_nonneg ..)) h

theorem step_proj (h : Hop s ω p q) (d : Dir) :
    coord d q.1 ≤ coord d p.1 + 1 := by
  by_contra! e
  obtain ⟨a,_⟩ := h.cross (le_of_lt (lt_add_one _)) e
  omega


theorem paid_far {m : ℕ} (hn : 2*m+2 ≤ n)
    (he : g.2.1 ∈ forwardEdges (apron d n) d)
    (h : accepts (real ω) s (rectangle d n) ∅ g (rightOrSide d n l)) :
    Far s ω (rectangle d n) (Iic l) m (entry (rectangle d n) g) := by
  obtain ⟨x,hx,hg⟩ := Finset.mem_image.mp he
  have he' := (apron_gate hx (by omega) (g.1,g.2.2)).2
  rw [show here x d (g.1,g.2.2) = g from Prod.ext rfl (Prod.ext hg rfl)] at he'
  obtain ⟨hd,_,z,hz,y,j,v,hy,hout,hpos,hc⟩ := h
  obtain ⟨w,hw⟩ := hz.shape
  have hs : z.1.1 = y := congrArg Prod.fst (List.cons.inj (hw.symm.trans hy)).1
  subst y
  cases hz with
  | refl => exact (hout hd.2).elim
  | @tail u z h e =>
    have hl : cost u.2 ≤ l := by
      rw [e.2.2,cost,List.map_cons,List.sum_cons] at hc
      exact (Nat.le_add_left _ _).trans hc
    refine ⟨u.1,_,hl,history.track h e.1.1,?_⟩
    rw [he']
    by_cases ho : z.1.1 ∈ square (2*n)
    · have hn' : (n:ℤ) ≤ coord d z.1.1 := not_lt.mp fun hlt => hout ⟨hpos,hlt,ho⟩
      have a := step_proj e.2.1 d
      refine ⟨d,?_⟩
      change coord d (move x d) + 2*(m:ℤ) ≤ _
      rw [coord_move,(apron_proj hx).1]
      omega
    obtain ⟨f,hf⟩ := coord_out ho
    have a := step_proj e.2.1 f
    have hm : move x d ∈ square (n+1) := by
      have h' := (apron_proj hx).2
      simp only [square,Finset.mem_product,Finset.mem_Icc] at h' ⊢
      rcases d with ⟨_|_,_|_⟩ <;> simp [move,step] <;> omega
    refine ⟨f,?_⟩
    change coord f (move x d) + 2*(m:ℤ) ≤ _
    have := coord_mem hm f
    omega

theorem paid_le (s : ℝ) (d : Dir) {m : ℕ} (hn : 2*m+2 ≤ n) (l : ℕ) (ω : Sample) :
    paid s d n l ω ≤ farCount s (rectangle d n) (forwardEdges (apron d n) d) m (Iic l) ω := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro g hg
  obtain ⟨hp,a⟩ := Finset.mem_filter.mp hg
  exact Finset.mem_filter.mpr ⟨hp,(traveled_iff a.1 a.2.1).mpr
    (paid_far hn (mem_pins.mp hp).2.1 a)⟩

theorem paid_upper (s : ℝ) (d : Dir) {m h : ℕ} (hm : 0 < m) (hn : 2*m+2 ≤ n)
    (hr : 2*n ≤ h*m) (l : ℕ) :
    (∫ ω, paid s d n l ω ∂law s) ≤ factor h * (m * fastFlux s m l) := by
  refine (integral_mono (paid_concentrated s d n l).finite
    (far_concentrated _ _ _ _ _).finite (paid_le s d hn l)).trans
    (far_mean_time s _ ?_ hm l)
  exact fun _ hx => square_mono hr hx.2.2


end Dial
end Trace
end Toth
