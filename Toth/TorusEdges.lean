module

public import Toth.Stabilization

/-! The finite boxes carry all the undirected nearest-neighbour bonds on a simple square torus. -/

@[expose] public section
noncomputable section

open Classical Function

namespace Toth
namespace Torus

def sites (L : ℕ) : Finset Site :=
  Finset.Icc (lo L) (hi L) ×ˢ Finset.Icc (lo L) (hi L)

variable {L : ℕ} {x y : Site} {e f : Edge}

theorem sites_mem : x ∈ sites L ↔
    (lo L ≤ x.1 ∧ x.1 ≤ hi L) ∧ lo L ≤ x.2 ∧ x.2 ≤ hi L := by
  simp [sites]

theorem bonds_mem : e ∈ bonds L ↔ e.1 ∈ sites L := by simp [sites,bonds]

theorem sizes (L : ℕ) :
    (sites L).card = (L+3)^2 ∧ (bonds L).card = (L+3)^2 * 2 := by
  have k : (Finset.Icc (lo L) (hi L)).card = L+3 := by
    rw [Int.card_Icc,hi]
    omega
  simp [sites,bonds,Finset.card_product,k,pow_two]

def forward (L : ℕ) (a b : ℤ) : Prop :=
  b-a = 1 ∨ a-b = (L:ℤ)+2

theorem advance {a b : ℤ} (ha : lo L ≤ a ∧ a ≤ hi L) (hb : lo L ≤ b ∧ b ≤ hi L) :
    nextCoord L a = b ↔ forward L a b := by
  unfold nextCoord forward
  unfold hi at *
  split <;> omega

def along (L : ℕ) (x y : Site) : Prop :=
  (forward L x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ forward L x.2 y.2)

def adjacent (L : ℕ) (x y : Site) : Prop :=
  (x.1 = y.1 ∧ (|x.2-y.2| = 1 ∨ |x.2-y.2| = (L:ℤ)+2)) ∨
  (x.2 = y.2 ∧ (|x.1-y.1| = 1 ∨ |x.1-y.1| = (L:ℤ)+2))

theorem directions : adjacent L x y ↔ along L x y ∨ along L y x := by
  unfold adjacent along forward
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> omega

theorem asymmetric (h : along L x y) : ¬along L y x := by
  unfold along forward at *
  omega

theorem lands (h : e ∈ bonds L) : endpoint L e ∈ sites L := by
  have a := sites_mem.mp (bonds_mem.mp h)
  rw [sites_mem]
  unfold endpoint nextCoord
  unfold hi at *
  split <;> simp only <;> split <;> omega

theorem represents (h : e ∈ bonds L) : along L e.1 (endpoint L e) := by
  have a := sites_mem.mp (bonds_mem.mp h)
  have b := sites_mem.mp (lands h)
  rw [along,← advance a.1 b.1,← advance a.2 b.2]
  cases e with
  | mk x d => cases d <;> simp [endpoint]

theorem realize (hx : x ∈ sites L) (hy : y ∈ sites L) (h : along L x y) :
    ∃ e ∈ bonds L, e.1 = x ∧ endpoint L e = y := by
  have a := sites_mem.mp hx
  have b := sites_mem.mp hy
  rw [along,← advance a.1 b.1,← advance a.2 b.2] at h
  rcases h with h|h
  · exact ⟨(x,false),bonds_mem.mpr hx,rfl,Prod.ext h.1 h.2⟩
  exact ⟨(x,true),bonds_mem.mpr hx,rfl,Prod.ext h.1 h.2⟩

theorem unique_dir (h : e ∈ bonds L) (k : f ∈ bonds L)
    (u : e.1 = f.1) (v : endpoint L e = endpoint L f) : e = f := by
  rcases e with ⟨x,d⟩
  rcases f with ⟨y,t⟩
  change x = y at u
  subst y
  have a := (sites_mem.mp (bonds_mem.mp h)).1
  have b := (sites_mem.mp (bonds_mem.mp k)).2
  change lo L ≤ x.1 ∧ x.1 ≤ hi L at a
  change lo L ≤ x.2 ∧ x.2 ≤ hi L at b
  cases d <;> cases t <;> simp [endpoint,Prod.ext_iff,nextCoord,hi] at v ⊢ <;>
    unfold hi at a b <;> split_ifs at v <;> omega

def joins (L : ℕ) (e : Edge) (x y : Site) : Prop :=
  e ∈ bonds L ∧ ((e.1 = x ∧ endpoint L e = y) ∨ (e.1 = y ∧ endpoint L e = x))

theorem joins_unique (a : joins L e x y) (b : joins L f x y) : e = f := by
  have ne := asymmetric (represents a.1)
  have k := represents b.1
  rcases a with ⟨he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    rcases b with ⟨hf,⟨u,v⟩|⟨u,v⟩⟩
  · exact unique_dir he hf u.symm v.symm
  · exact False.elim (ne (by rwa [u,v] at k))
  · exact False.elim (ne (by rwa [u,v] at k))
  exact unique_dir he hf u.symm v.symm

/-- There is exactly one clock for each adjacent unordered pair, including at the seams. -/
theorem simple (hx : x ∈ sites L) (hy : y ∈ sites L) :
    adjacent L x y ↔ ∃! e, joins L e x y := by
  rw [directions]
  constructor
  · rintro (h|h)
    · obtain ⟨e,r,t⟩ := realize hx hy h
      have p : joins L e x y := ⟨r,.inl t⟩
      exact ⟨e,p,fun _ q => joins_unique q p⟩
    obtain ⟨e,r,t⟩ := realize hy hx h
    have p : joins L e x y := ⟨r,.inr t⟩
    exact ⟨e,p,fun _ q => joins_unique q p⟩
  rintro ⟨e,⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩,_⟩
  · exact .inl (represents k)
  exact .inr (represents k)

theorem run_outside (h : x ∉ sites L) {w : List Tick} (hw : ∀ t ∈ w, t.1 ∈ bonds L) :
    run (endpoint L) w x = x := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have k := hw t (List.mem_cons_self ..)
    have u : x ≠ t.1.1 := fun e => h (e.symm ▸ bonds_mem.mp k)
    have v : x ≠ endpoint L t.1 := fun e => h (e.symm ▸ lands k)
    unfold run
    rw [List.foldl_cons,Equiv.swap_apply_of_ne_of_ne u v]
    exact ih fun _ j => hw _ (List.mem_cons_of_mem _ j)

/-- The deterministic rule gives a permutation with support inside the representatives. -/
theorem permutation (s : ℝ) (L : ℕ) (ω : Sample) :
    Bijective (box s L ω) ∧ ∀ x ∉ sites L, box s L ω x = x := by
  unfold box
  generalize List.range (pieces s) = is
  induction is using List.reverseRecOn with
  | nil => exact ⟨bijective_id,fun _ _ => rfl⟩
  | append_singleton is i ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨(run_bijective ..).comp ih.1,fun x hx => ?_⟩
    rw [ih.2 x hx]
    exact run_outside hx fun _ ht => (mem_word.mp ht).1

end Torus
end Toth
