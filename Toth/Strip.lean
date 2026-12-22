module

public import Toth.Trace

/-! First exits produce distinct strip crossings for distinct infinite orbits. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Trace

def axis (a : Bool) (x : Site) : ℤ := if a then x.2 else x.1

def coord (d : Dir) (x : Site) : ℤ := if d.1 then axis d.2 x else -axis d.2 x

def along (d : Dir) (x : Site) : ℤ := axis (!d.2) x

def wall (d : Dir) (r z : ℤ) : Site :=
  let u := if d.1 then r else -r
  if d.2 then (z,u) else (u,z)

theorem decompose (d : Dir) (x : Site) : wall d (coord d x) (along d x) = x := by
  rcases d with ⟨_ | _, _ | _⟩ <;> simp [wall,coord,along,axis]

@[simp] theorem wall_coord (d : Dir) (r z : ℤ) : coord d (wall d r z) = r := by
  rcases d with ⟨_ | _, _ | _⟩ <;> simp [wall,coord,axis]

theorem coord_add (d : Dir) (x y : Site) : coord d (x+y) = coord d x + coord d y := by
  rcases d with ⟨_ | _, _ | _⟩ <;> simp [coord,axis] <;> omega

theorem along_mem {m : ℕ} {x : Site} (h : x ∈ square m) (d : Dir) :
    along d x ∈ Finset.Icc (-(m:ℤ)) m := by
  rcases d with ⟨a,_|_⟩
  · exact (Finset.mem_product.mp h).2
  exact (Finset.mem_product.mp h).1

theorem coord_mem {m : ℕ} {x : Site} (h : x ∈ square m) (d : Dir) :
    coord d x ≤ m := by
  simp only [square,Finset.mem_product,Finset.mem_Icc] at h
  rcases d with ⟨_ | _, _ | _⟩ <;> simp only [coord,axis,Bool.false_eq_true,
    ↓reduceIte] <;> omega

theorem coord_out {m : ℕ} {x : Site} (h : x ∉ square m) :
    ∃ d, (m:ℤ) < coord d x := by
  simp only [square,Finset.mem_product,Finset.mem_Icc] at h
  by_contra! e
  have a := e (true,true)
  have b := e (true,false)
  have c := e (false,true)
  have d := e (false,false)
  simp [coord,axis] at a b c d
  omega

abbrev Index := ℕ × ℕ

def landing (x : Site) (d : Dir) (k : Index) : Point :=
  (move x d,k.1,some (leg x d,k.2))

def Active (s : ℝ) (ω : Sample) (x : Site) (d : Dir) (k : Index) :=
  k.1 < pieces s ∧ k.2 < (ω k.1 (leg x d)).1

def Beyond (s : ℝ) (ω : Sample) (d : Dir) (h : ℤ) (a b : Point) :=
  Relation.ReflTransGen (fun p q => Hop s ω p q ∧ h < coord d q.1) a b

def Through (s : ℝ) (ω : Sample) (x : Site) (d : Dir) (n : ℕ) (k : Index) :=
  Active s ω x d k ∧ ∃ y, Beyond s ω d (coord d x) (landing x d k) y ∧
    coord d x + n ≤ coord d y.1

variable {s : ℝ} {ω : Sample} {p q r : Point} {d : Dir} {x : Site} {n : ℕ} {k : Index}

theorem Through.shorten (h : Through s ω x d n k) {m : ℕ} (e : m ≤ n) :
    Through s ω x d m k := by
  obtain ⟨a,y,b,c⟩ := h
  exact ⟨a,y,b,by omega⟩

theorem Hop.cross {t : ℤ} (h : Hop s ω p q)
    (a : coord d p.1 ≤ t) (b : t < coord d q.1) :
    coord d p.1 = t ∧ ∃ k : Index, Active s ω p.1 d k ∧ q = landing p.1 d k := by
  obtain ⟨hi,e⟩ := h
  rcases e with ⟨_,rfl⟩|⟨⟨⟨y,z⟩,j⟩,⟨⟨adj,occ,_⟩,_⟩,rfl⟩
  · exact (b.not_ge a).elim
  refine And.intro ?_ ?_ <;> try refine ⟨(p.2.1,j),⟨hi,?_⟩,?_⟩
  all_goals
    rcases p with ⟨x,i,r⟩
    change x = y ∨ x = tip (y,z) at adj
    change j < (ω i (y,z)).1 at occ
    rcases adj with e|e <;> subst x
    all_goals
      simp only [jump,Equiv.swap_apply_left,Equiv.swap_apply_right] at b ⊢
      rcases d with ⟨_|_,_|_⟩ <;> cases z <;>
        simp [coord,axis,tip,step,landing,leg,move] at a b ⊢ <;>
        first | exact occ | omega

def Inside (s : ℝ) (ω : Sample) (m : ℕ) (a b : Point) :=
  Relation.ReflTransGen (fun p q => Hop s ω p q ∧ p.1 ∈ square m) a b

theorem Inside.path {m : ℕ} (e : Inside s ω m p q) : Path s ω p q :=
  Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ e

theorem exit_path {m : ℕ} (h : Path s ω p q) (e : q.1 ∉ square m) :
    ∃ a, Inside s ω m p a ∧ a.1 ∉ square m := by
  have aux {b : Point} (r : Path s ω p b) :
      Inside s ω m p b ∨ ∃ a, Inside s ω m p a ∧ a.1 ∉ square m := by
    induction r with
    | refl => exact .inl .refl
    | @tail u _ _ f hr =>
      rcases hr with hr|hr
      · by_cases hu : u.1 ∈ square m
        · exact .inl (.tail hr ⟨f,hu⟩)
        exact .inr ⟨u,hr,hu⟩
      exact .inr hr
  exact (aux h).elim (fun hq => ⟨q,hq,e⟩) id

theorem last_departure {m : ℕ} (h : Inside s ω m p q)
    {t : ℤ} (a : coord d p.1 ≤ t) (b : t < coord d q.1) :
    ∃ x ∈ square m, coord d x = t ∧ ∃ k : Index, Active s ω x d k ∧
      Path s ω p (landing x d k) ∧ Beyond s ω d t (landing x d k) q := by
  induction h with
  | refl => exact (b.not_ge a).elim
  | @tail y z h e ih =>
    rcases le_or_gt (coord d y.1) t with hy|hy
    · obtain ⟨he,k,hk,rfl⟩ := e.1.cross hy b
      exact ⟨y.1,e.2,he,k,hk,.tail (Inside.path h) e.1,.refl⟩
    obtain ⟨x,hx,he,k,hk,hr,ht⟩ := ih hy
    exact ⟨x,hx,he,k,hk,hr,.tail ht ⟨e.1,b⟩⟩

theorem crossing (h : ∀ i, Regular (ω i)) (hx : x ∈ square n)
    (hi : InfiniteAt (plane s ω) x) :
    ∃ d : Dir, ∃ z ∈ Finset.Icc (-(2*(n:ℤ))) (2*(n:ℤ)), ∃ k : Index,
      Through s ω (wall d n z) d n k ∧ Path s ω (base x) (landing (wall d n z) d k) := by
  have ex : ∃ i, (plane s ω)^[i] x ∉ square (2*n) := by
    by_contra! no
    obtain ⟨a,_,b,_,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range ((square (2*n)).card+1)) (t := square (2*n))
      (f := fun n => (plane s ω)^[n] x) (by simp) (fun i _ => no i)
    exact hne (hi.unique he (stable_plane h).1.1)
  obtain ⟨a,ha⟩ := ex
  obtain ⟨y,hy,ho⟩ := exit_path (base_path h s x a) ha
  obtain ⟨d,hd⟩ := coord_out ho
  obtain ⟨v,hv,e,k,hk,hr,ht⟩ := last_departure hy (t := n) (d := d) (coord_mem hx d)
    (by omega)
  refine ⟨d,along d v,by simpa using along_mem hv d,k,?_⟩
  rw [← e,decompose]
  exact ⟨⟨hk,y,e.symm ▸ ht,by omega⟩,hr⟩

end Trace
end Toth
