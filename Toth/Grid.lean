module

public import Toth.StripPass
public import Toth.Escape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! A finite grid of strip counts dominates long disjoint portions of paths. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter

namespace Toth
namespace Trace

namespace Grid


abbrev Row := Dir × ℤ

def rows (h : ℕ) : Finset Row :=
  Finset.univ ×ˢ Finset.Icc (-(h:ℤ)) (h:ℤ)

theorem rows_card (h : ℕ) : (rows h).card = 4 * (2*h+1) := by
  rw [rows,Finset.card_product,Int.card_Icc,Finset.card_univ]
  have e : Fintype.card Dir = 4 := by simp [Dir,Fintype.card_prod]
  rw [e]
  omega

def line (h n : ℕ) (r : Row) :=
  (Finset.Icc (-((h*n:ℕ):ℤ)) ((h*n:ℕ):ℤ)).image (wall r.1 (r.2*n))

@[simp] theorem along_wall (d : Dir) (r z : ℤ) : along d (wall d r z) = z := by
  rcases d with ⟨c,_|_⟩ <;> simp [along,wall,axis]

theorem line_card (h n : ℕ) (r : Row) : (line h n r).card = 2*(h*n)+1 := by
  rw [line,Finset.card_image_of_injective,Int.card_Icc]
  · omega
  intro a b e
  simpa using congrArg (along r.1) e

theorem line_coord {h n : ℕ} {r : Row} {x : Site} (hx : x ∈ line h n r) :
    coord r.1 x = r.2 * n := by
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
  exact wall_coord ..

theorem mem_line {h n : ℕ} {r : Row} {x : Site} (hx : x ∈ square (h*n))
    (e : coord r.1 x = r.2 * n) : x ∈ line h n r :=
  Finset.mem_image.mpr ⟨_,along_mem hx r.1,by rw [← e,decompose]⟩

def crossingSet (s : ℝ) (ω : Sample) (B : Set ℕ) (n : ℕ) (d : Dir) (x : Site) :=
  (ports s ω x d).filter (Dial.proceeds s ω d (coord d x) n B x)

theorem mem_crossing {s : ℝ} {ω : Sample} {B : Set ℕ} {n : ℕ} {d : Dir} {x : Site} {k : Index} :
    k ∈ crossingSet s ω B n d x ↔ Dial.proceeds s ω d (coord d x) n B x k := by
  rw [crossingSet,Finset.mem_filter,mem_ports]
  exact ⟨And.right,fun e => ⟨e.1,e⟩⟩

def units (s : ℝ) (ω : Sample) (B : Set ℕ) (h n : ℕ) (r : Row) :=
  (line h n r).sigma (crossingSet s ω B n r.1)

def tallyRow (s : ℝ) (h n : ℕ) (B : Set ℕ) (r : Row) (ω : Sample) : ℝ :=
  (units s ω B h n r).card

def volume (s : ℝ) (h n : ℕ) (B : Set ℕ) (ω : Sample) : ℝ :=
  ∑ r ∈ rows h, tallyRow s h n B r ω

variable {s : ℝ} {ω : Sample} {U : Set Site} {h n : ℕ} {p q : Point} {B : Set ℕ}

theorem tallyRow_concentrated (s : ℝ) (h : ℕ) (hn : 0 < n) (B : Set ℕ) (r : Row) :
    Concentrated (law s) (tallyRow s h n B r) := by
  suffices tallyRow s h n B r =
      Dial.number s (Dial.forwardEdges (line h n r) r.1) (above r.1 (r.2*n)) ∅
        (Dial.test r.1 (r.2*n) n B) by rw [this]; exact Dial.bounded_sources ..
  funext ω
  rw [tallyRow,units,Finset.card_sigma,Nat.cast_sum]
  symm
  apply Dial.total_test (fun _ hx => line_coord hx) hn
  intro x hx k
  rw [mem_crossing,line_coord hx]

theorem grid_point {a : ℤ} (low : -(h:ℤ) * n ≤ a) (high : a ≤ (h:ℤ) * n) (hn : 0 < n) :
    ∃ i ∈ Finset.Icc (-(h:ℤ)) (h:ℤ), a ≤ i * n ∧ i * n < a + n := by
  have hp : 0 < (n:ℤ) := by exact_mod_cast hn
  refine ⟨-((-a) / n),Finset.mem_Icc.mpr ⟨?_,?_⟩,?_,?_⟩
  · rw [neg_le_neg_iff,Int.ediv_le_iff_le_mul hp]
    rw [neg_mul] at low
    omega
  · have e := (Int.le_ediv_iff_mul_le hp).mpr (show -(h:ℤ)*n ≤ -a by rw [neg_mul]; omega)
    omega
  · rw [neg_mul]
    have := Int.ediv_mul_le (-a) hp.ne'
    omega
  rw [neg_mul]
  have e := (Int.ediv_le_iff_le_mul (x := -a) (y := -a / n) hp).mp le_rfl
  omega

theorem get_row (sub : U ⊆ (square (h*n) : Set Site)) (hn : 0 < n)
    (closed : IsLowerSet B) (hp : p.1 ∈ U) {l : ℕ} (hl : l ∈ B)
    (tr : Track s ω U p q l) {d : Dir} (dist : coord d p.1 + 2*(n:ℤ) ≤ coord d q.1) :
    ∃ r ∈ rows h, ∃ z ∈ units s ω B h n r, ∃ m,
      Track s ω U p (landing z.1 r.1 z.2) m := by
  have e := sub hp
  have low : -(h:ℤ) * n ≤ coord d p.1 := by
    rw [neg_mul,← Nat.cast_mul]
    simp only [Finset.mem_coe,square,Finset.mem_product,Finset.mem_Icc] at e
    rcases d with ⟨_|_,_|_⟩ <;> simp [coord,axis] <;> omega
  obtain ⟨i,hi,ha,hb⟩ := grid_point low (by rw [← Nat.cast_mul]; exact coord_mem e d) hn
  obtain ⟨x,hx,hxi,k,hk,u,v,g,f,he⟩ := tr.depart hp ha (by omega : i * n < coord d q.1)
  refine ⟨(d,i),Finset.mem_product.mpr ⟨Finset.mem_univ _,hi⟩,⟨x,k⟩,
    Finset.mem_sigma.mpr ⟨mem_line (sub hx) hxi,mem_crossing.mpr ?_⟩,u,g⟩
  rw [hxi]
  exact ⟨hk,q,v,f,by change i*n+(n:ℤ) ≤ coord d q.1; omega,closed (by omega : v ≤ l) hl⟩

def Far (s : ℝ) (ω : Sample) (U : Set Site) (B : Set ℕ) (n : ℕ) (p : Point) :=
  ∃ q l, l ∈ B ∧ Track s ω U p q l ∧ ∃ d, coord d p.1 + 2*(n:ℤ) ≤ coord d q.1

theorem domination {A : Finset Point} (sub : U ⊆ (square (h*n) : Set Site))
    (hn : 0 < n) (closed : IsLowerSet B)
    (starts : ∀ p ∈ A, Inlet s ω U p) (long : ∀ p ∈ A, Far s ω U B n p) :
    (A.card:ℝ) ≤ volume s h n B ω := by
  have aux (x : A) : ∃ r ∈ rows h, ∃ z ∈ units s ω B h n r, ∃ m,
      Track s ω U x.val (landing z.1 r.1 z.2) m := by
    obtain ⟨_,_,hl,tr,d,hd⟩ := long x x.prop
    exact get_row sub hn closed (starts x x.prop).2.1 hl tr hd
  choose r hr z hz m hm using aux
  let D := (rows h).sigma (units s ω B h n)
  let f : A → D := fun x => ⟨⟨r x,z x⟩,Finset.mem_sigma.mpr ⟨hr x,hz x⟩⟩
  have inj : Injective f := by
    intro x y e
    let arrive (u : D) := landing u.val.2.1 u.val.1.1 u.val.2.2
    have a : landing (z x).1 (r x).1 (z x).2 = landing (z y).1 (r y).1 (z y).2 :=
      congrArg arrive e
    have t := hm x
    rw [a] at t
    exact Subtype.ext (t.recover (starts x x.prop) (hm y) (starts y y.prop)).1
  have hc : A.card ≤ D.card := by simpa using Fintype.card_le_of_injective _ inj
  rw [show volume s h n B ω = (D.card:ℝ) by simp [D,volume,tallyRow,Finset.card_sigma]]
  exact Nat.cast_le.mpr hc


theorem all_rates (s : ℝ) (h n : ℕ) (r : Row) :
    (∫ ω, tallyRow s h n univ r ω ∂law s) = ((2:ℝ)*h*n+1) * flux s n := by
  have eq (ω : Sample) (x : Site) :
      crossingSet s ω univ n r.1 x = passes s ω x r.1 n := by
    ext k
    rw [mem_crossing,mem_passes,Dial.proceeds,Through]
    refine and_congr Iff.rfl ⟨fun ⟨y,_,g,e,_⟩ => ⟨y,g.beyond,e⟩,fun ⟨y,g,e⟩ => ?_⟩
    obtain ⟨i,a⟩ := g.track
    exact ⟨y,i,a,e,mem_univ _⟩
  have f : tallyRow s h n univ r = fun ω => ∑ x ∈ line h n r, count s x r.1 n ω := by
    funext ω
    simp [tallyRow,units,Finset.card_sigma,eq,count]
  rw [f,Dial.strip_mean,line_card]
  push_cast
  ring

theorem fast_rates (s : ℝ) (h n l : ℕ) (r : Row) :
    (∫ ω, tallyRow s h n (Iic l) r ω ∂law s) = ((2:ℝ)*h*n+1) * fastFlux s n l := by
  have eq (ω : Sample) (x : Site) :
      crossingSet s ω (Iic l) n r.1 x = fast s ω x r.1 n l := by
    ext k
    rw [mem_crossing,mem_fast]
    rfl
  have f : tallyRow s h n (Iic l) r = fun ω => ∑ x ∈ line h n r, tally s x r.1 n l ω := by
    funext ω
    simp [tallyRow,units,Finset.card_sigma,eq,tally]
  rw [f,Dial.strip_time_mean,line_card]
  push_cast
  ring


def factor (h : ℕ) : ℝ := 4 * (2*h+1:ℝ)^2

theorem volume_int (s : ℝ) (h : ℕ) (hn : 0 < n) (B : Set ℕ) :
    Integrable (volume s h n B) (law s) :=
  integrable_finsetSum _ (fun r _ => (tallyRow_concentrated s h hn B r).finite)

theorem volume_mean {u : ℝ} (s : ℝ) (h : ℕ) (hn : 0 < n) (hu : 0 ≤ u)
    (hm : ∀ r : Row, (∫ ω, tallyRow s h n B r ω ∂law s) = ((2:ℝ)*h*n+1)*u) :
    (∫ ω, volume s h n B ω ∂law s) ≤ factor h * (n*u) := by
  unfold volume
  rw [integral_finsetSum _ (fun r _ => (tallyRow_concentrated s h hn B r).finite)]
  simp only [hm,Finset.sum_const,nsmul_eq_mul,rows_card]
  push_cast
  have e : (2:ℝ)*h*n+1 ≤ (2*h+1)*n := by
    have : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e hu)
    (by positivity : 0 ≤ (4:ℝ)*(2*h+1))).trans
  exact le_of_eq (by unfold factor; ring)

theorem mean (s : ℝ) (h : ℕ) (hn : 0 < n) :
    (∫ ω, volume s h n univ ω ∂law s) ≤ factor h * conductance s n :=
  volume_mean s h hn (flux_nonneg ..) (all_rates s h n)

theorem mean_time (s : ℝ) (h : ℕ) (hn : 0 < n) (l : ℕ) :
    (∫ ω, volume s h n (Iic l) ω ∂law s) ≤ factor h * (n * fastFlux s n l) :=
  volume_mean s h hn (fastFlux_nonneg ..) (fast_rates s h n l)


end Grid
end Trace
end Toth
