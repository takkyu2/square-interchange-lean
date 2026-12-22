module

public import Toth.Wide

/-! Strip crossing counts, with or without a time limit, are single-path tests. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter

namespace Toth
namespace Trace

namespace Dial


variable {s : ℝ} {ω : Sample} {U : Set Site} {p q : Point}
    {d : Dir} {i n l : ℕ} {r : ℤ} {x : Site} {k : Index} {g : Pin}

def cost (L : Logbook) : ℕ := (L.map Prod.snd).sum

def test (d : Dir) (r : ℤ) (n : ℕ) (B : Set ℕ) (_ : Edge) (L : Logbook) :=
  ∃ y j l, L = (y,j)::l ∧ r + n ≤ coord d y ∧ cost L ∈ B

def here (x : Site) (d : Dir) (k : Index) : Pin := (k.1,leg x d,k.2)

theorem here_inj (d : Dir) {x y : Site} {k j : Index} (e : here x d k = here y d j) :
    x = y ∧ k = j := by
  cases h : d.1 <;> simp [here,leg,h] at e <;> exact ⟨e.2.1,Prod.ext e.1 e.2.2⟩

theorem entry_here (x : Site) (d : Dir) (k : Index) :
    door (above d (coord d x)) (leg x d) ∧
    entry (above d (coord d x)) (here x d k) = landing x d k := by
  have hx : x ∉ above d (coord d x) := by simp [above]
  have hm : move x d ∈ above d (coord d x) := by simp [above,coord_move]
  rcases d with ⟨_|_,a⟩ <;> simp [leg,move] at hm ⊢ <;>
    simp [door,src,dst,entry,here,landing,leg,tip,move,hm,hx]

theorem history.shape {z : Point × Logbook} (h : history (real ω) s U ∅ g z) :
    ∃ l, z.2 = letter z.1 :: l := by
  cases h with
  | refl => exact ⟨_,rfl⟩
  | tail _ e => exact ⟨_,e.2.2⟩

theorem history.track {z : Point × Logbook} (h : history (real ω) s U ∅ g z)
    (e : z.1.1 ∈ U) :
    Track s ω U (entry U g) z.1 (cost z.2) := by
  induction h with
  | refl =>
    have hz : charge (entry U g) = 0 := by simp [charge,timeZero,entry]
    simp only [cost,List.map_cons,letter,List.map_nil,List.sum_cons,List.sum_nil,hz,add_zero]
    exact .nil
  | @tail x y _ k ih =>
    rw [show cost y.2 = cost x.2 + charge y.1 by
      rw [k.2.2,cost,List.map_cons,List.sum_cons,add_comm]; rfl]
    exact .snoc (ih k.1.1) k.2.1 e

theorem track_log (h : Track s ω U p q i) (he : entry U g = p) (hp : p.1 ∈ U) :
    ∃ L, history (real ω) s U ∅ g (q,L) ∧ cost L = i := by
  subst p
  induction h with
  | nil =>
    exact ⟨_,.refl,by simp [cost,letter,charge,timeZero,entry]⟩
  | @snoc u v i h e _ ih =>
    obtain ⟨L,hl,hc⟩ := ih
    refine ⟨letter v :: L,.tail hl ⟨⟨h.end_mem hp,fun _ => notMem_empty _⟩,e,rfl⟩,?_⟩
    rw [← hc,cost,List.map_cons,List.sum_cons,add_comm]; rfl

theorem test_iff {B : Set ℕ} (hr : coord d x = r) (hn : 0 < n) (hi : k.1 < pieces s) :
    accepts (real ω) s (above d r) ∅ (here x d k) (test d r n B) ↔
      Active s ω x d k ∧ ∃ y i, Track s ω (above d r) (landing x d k) y i ∧
        r + n ≤ coord d y.1 ∧ i ∈ B := by
  subst r
  obtain ⟨hd,he⟩ := entry_here x d k
  constructor
  · rintro ⟨_,hl,z,h,y,j,L,eq,hy,hb⟩
    obtain ⟨M,hm⟩ := h.shape
    have hx : z.1.1 = y := congrArg Prod.fst (List.cons.inj (hm.symm.trans eq)).1
    rw [← hx] at hy
    have ht := h.track (by change coord d x < coord d z.1.1; omega)
    rw [he] at ht
    exact ⟨⟨hi,hl⟩,_,_,ht,hy,hb⟩
  rintro ⟨ha,y,i,ht,hb,hf⟩
  have hm : (landing x d k).1 ∈ above d (coord d x) := by simp [landing,above,coord_move]
  obtain ⟨L,hl,rfl⟩ := track_log ht he hm
  obtain ⟨M,e⟩ := hl.shape
  exact ⟨hd,ha.2,(y,L),hl,y.1,charge y,M,e,hb,hf⟩


def forwardEdges (A : Finset Site) (d : Dir) := A.image fun x => leg x d

def proceeds (s : ℝ) (ω : Sample) (d : Dir) (r : ℤ) (n : ℕ) (B : Set ℕ) (x : Site)
    (k : Index) :=
  Active s ω x d k ∧ ∃ y i, Track s ω (above d r) (landing x d k) y i ∧
    r + n ≤ coord d y.1 ∧ i ∈ B

theorem total_test {A : Finset Site} (hr : ∀ x ∈ A, coord d x = r) (hn : 0 < n)
    (B : Set ℕ) (G : Site → Finset Index)
    (eq : ∀ x ∈ A, ∀ k, k ∈ G x ↔ proceeds s ω d r n B x k) :
    number s (forwardEdges A d) (above d r) ∅ (test d r n B) ω =
      ∑ x ∈ A, ((G x).card : ℝ) := by
  have ha : accepted s (forwardEdges A d) (above d r) ∅ (test d r n B) ω =
      (A.sigma G).image (fun z => here z.1 d z.2) := by
    ext g
    rw [accepted,Finset.mem_filter,mem_pins,Finset.mem_image]
    constructor
    · rintro ⟨⟨hi,hf,_⟩,e⟩
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hf
      let k : Index := (g.1,g.2.2)
      have h : here x d k = g := Prod.ext rfl (Prod.ext he rfl)
      exact ⟨⟨x,k⟩,Finset.mem_sigma.mpr ⟨hx,(eq x hx k).mpr
        ((test_iff (k := k) (B := B) (hr x hx) hn hi).mp (by rwa [h]))⟩,h⟩
    rintro ⟨⟨x,k⟩,h,rfl⟩
    obtain ⟨hx,hk⟩ := Finset.mem_sigma.mp h
    have h' := (eq x hx k).mp hk
    exact ⟨⟨h'.1.1,Finset.mem_image.mpr ⟨x,hx,rfl⟩,h'.1.2⟩,
      (test_iff (hr x hx) hn h'.1.1).mpr h'⟩
  rw [number,ha,Finset.card_image_of_injective,Finset.card_sigma,Nat.cast_sum]
  rintro ⟨x,k⟩ ⟨y,j⟩ h
  obtain ⟨rfl,rfl⟩ := here_inj d (x := x) (y := y) (k := k) (j := j) h
  rfl


theorem strip (s : ℝ) {A : Finset Site} (hr : ∀ x ∈ A, coord d x = r) (hn : 0 < n) :
    Concentrated (law s) (fun ω => ∑ x ∈ A, count s x d n ω) := by
  have h : number s (forwardEdges A d) (above d r) ∅ (test d r n univ) =
      fun ω => ∑ x ∈ A, count s x d n ω := by
    funext ω
    apply total_test hr hn univ (fun x => passes s ω x d n)
    intro x hx k
    rw [mem_passes,proceeds,Through,hr x hx]
    refine and_congr Iff.rfl ⟨fun ⟨y,h,e⟩ => ?_,fun ⟨y,_,h,e,_⟩ => ⟨y,h.beyond,e⟩⟩
    obtain ⟨i,a⟩ := h.track
    exact ⟨y,i,a,e,mem_univ _⟩
  rw [← h]
  exact bounded_sources ..

theorem strip_time (s : ℝ) {A : Finset Site} (hr : ∀ x ∈ A, coord d x = r)
    (hn : 0 < n) (l : ℕ) :
    Concentrated (law s) (fun ω => ∑ x ∈ A, tally s x d n l ω) := by
  have h : number s (forwardEdges A d) (above d r) ∅ (test d r n (Iic l)) =
      fun ω => ∑ x ∈ A, tally s x d n l ω := by
    funext ω
    apply total_test hr hn (Iic l) (fun x => fast s ω x d n l)
    intro x hx k
    rw [mem_fast,proceeds,Quick,hr x hx]
    rfl
  rw [← h]
  exact bounded_sources ..


theorem strip_mean (s : ℝ) (A : Finset Site) (d : Dir) (n : ℕ) :
    (∫ ω, ∑ x ∈ A, count s x d n ω ∂law s) = A.card * flux s n := by
  rw [integral_finsetSum _ fun i _ => integrable_count ..,Frame.flux_eq d]
  simp [mean_count]

theorem strip_time_mean (s : ℝ) (A : Finset Site) (d : Dir) (n l : ℕ) :
    (∫ ω, ∑ x ∈ A, tally s x d n l ω ∂law s) = A.card * fastFlux s n l := by
  rw [integral_finsetSum _ fun i _ => integrable_tally ..,Frame.fastFlux_eq d]
  simp [mean_tally]


end Dial
end Trace
end Toth
