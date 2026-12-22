module

public import Toth.Early

/-! Retaining the two sides of an annular crossing after an ordered exchange. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Planar


open Wiring

variable {A B C : Type*} {cell : A → C} {S : C → Set Site} {keep : A → Bool}
  {r n m : ℕ} {p q l s t : List A} {a b : A} {x y u v : Site} {H U V : Set Site}
  {P Q F G : Path A B}

theorem Rim.mono (h : Rim U r n) (e : U ⊆ V) : Rim V r n := by
  obtain ⟨a,b,c,d,h,k,l,f⟩ := h
  have g (T) : U ∩ square n ∩ T ⊆ V ∩ square n ∩ T :=
    fun _ z => ⟨⟨e z.1.1,z.1.2⟩,z.2⟩
  exact ⟨a,b,c,d,h.mono (g _),k.mono (g _),l.mono (g _),f.mono (g _)⟩

theorem touched_mono (e : ∀ z ∈ p, z ∈ q) : touched cell S p ⊆ touched cell S q := by
  rintro z ⟨c,u,h⟩
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp u
  exact ⟨_,List.mem_map.mpr ⟨w,e _ hw,rfl⟩,h⟩

theorem Thread.turn (h : Thread cell S H (p ++ a :: t) x y)
    (k : Thread cell S H (q ++ b :: s) u v) (e : cell a = cell b) :
    Thread cell S H (p ++ a :: s) x v := by
  have k' : Thread cell S H ((q ++ [b]) ++ s) u v := by simpa using k
  obtain ⟨w,m,j⟩ := k'.suffix (u := cell a) ⟨b,q.reverse,by simp,e.symm⟩
  clear k' k
  induction p generalizing x with
  | nil =>
    cases h with
    | cons g i _ _ => exact .cons g i m j
  | cons z p ih =>
    cases h with
    | cons g i f c => exact .cons g i f (ih c)

theorem turned (h : Thread cell S H P.letters x y) (k : Thread cell S H Q.letters u v)
    (e : Exchange cell keep P Q F G) :
    Thread cell S H F.letters x v ∧ Thread cell S H G.letters u y := by
  obtain ⟨p,a,t,q,b,s,hp,hq,w,rfl,rfl⟩ := e
  rw [hp] at h
  rw [hq] at k
  exact ⟨h.turn k w.2.2.unit,k.turn h w.2.2.unit.symm⟩

def Near (cell : A → C) (S : C → Set Site) (n : ℕ) (q : List A) : Prop :=
  ∃ z ∈ touched cell S q, z ∈ square n

theorem Early.at_letter (h : Early cell S ((p ++ a :: t).filter keep)
    ((q ++ b :: s).filter keep) n) (e : MaskPivot cell keep p a t q b s) :
    ∃ z ∈ S (cell b), z ∈ square n := by
  simp only [List.filter_append,List.filter_cons_of_pos e.1,List.filter_cons_of_pos e.2.1] at h
  obtain ⟨_,_,_,w⟩ := h.before e.2.2
  rw [← e.2.2.unit]
  exact w a (by simp)

theorem Early.near (h : Early cell S (P.letters.filter keep) (Q.letters.filter keep) n)
    (e : Exchange cell keep P Q F G) : Near cell S n G.letters := by
  obtain ⟨p,a,t,q,b,s,hp,hq,w,rfl,rfl⟩ := e
  rw [hp,hq] at h
  obtain ⟨z,m,k⟩ := h.at_letter w
  exact ⟨z,⟨cell b,by simp,m⟩,k⟩

theorem sided (h : q ++ b :: s = l ++ t) (e : b ∉ l) :
    ∀ a ∈ l, a ∈ q := by
  induction l generalizing q with
  | nil => simp
  | cons a l ih =>
    cases q with
    | nil =>
      have g := (List.cons.inj h).1
      exact (e (List.mem_cons.mpr (.inl g))).elim
    | cons z q =>
      obtain ⟨rfl,w⟩ := List.cons.inj h
      intro v hv
      rcases List.mem_cons.mp hv with rfl|k
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih w (fun u => e (List.mem_cons_of_mem _ u)) _ k)

theorem other_side (h : q ++ b :: s = t ++ l) (e : b ∉ l) :
    ∀ a ∈ l, a ∈ s := by
  have g : s.reverse ++ b :: q.reverse = l.reverse ++ t.reverse := by
    simpa using congrArg List.reverse h
  intro v hv
  simpa using sided g (by simpa) v (List.mem_reverse.mpr hv)

structure Rings (cell : A → C) (S : C → Set Site) (r m n : ℕ) (l : List A) : Prop where
  center : Rim (touched cell S l) r m
  first : ∃ u v, l = u ++ v ∧ ¬ Near cell S m u ∧ Rim (touched cell S u) r n
  last : ∃ u v, l = u ++ v ∧ ¬ Near cell S m v ∧ Rim (touched cell S v) r n

theorem Rings.retain (g : Rings cell S r m n Q.letters)
    (h : Early cell S (P.letters.filter keep) (Q.letters.filter keep) m)
    (e : Exchange cell keep P Q F G) :
    Rim (touched cell S F.letters) r n ∧ Rim (touched cell S G.letters) r n := by
  obtain ⟨p,a,t,q,b,s,hp,hq,w,rfl,rfl⟩ := e
  rw [hp,hq] at h
  obtain ⟨z,m,k⟩ := h.at_letter w
  have absent {l : List A} {j : ℕ} (u : ¬Near cell S j l) (l' : z ∈ square j) : b ∉ l :=
    fun h => u ⟨z,⟨cell b,List.mem_map.mpr ⟨_,h,rfl⟩,m⟩,l'⟩
  constructor
  · obtain ⟨u,v,f,a,e⟩ := g.last
    exact e.mono (touched_mono fun i hi => List.mem_append_right _
      (List.mem_cons_of_mem _ (other_side (hq.symm.trans f) (absent a k) i hi)))
  obtain ⟨u,v,f,a,e⟩ := g.first
  exact e.mono (touched_mono fun i hi => List.mem_append_left _
    (sided (hq.symm.trans f) (absent a k) i hi))


def Conceals (cell : A → C) (S : C → Set Site) (keep : A → Bool) (r : ℕ)
    (l : List A) : Prop := ∀ z ∈ l, keep z = false → S (cell z) ⊆ square r

theorem hidden_after (h : Conceals cell S keep r P.letters)
    (k : Conceals cell S keep r Q.letters) (e : Exchange cell keep P Q F G) :
    Conceals cell S keep r F.letters ∧ Conceals cell S keep r G.letters := by
  have w : Conceals cell S keep r (F.letters ++ G.letters) := by
    intro z hz
    exact (List.mem_append.mp (e.perm.mem_iff.mpr hz)).elim (h _) (k _)
  exact ⟨fun z h => w z (List.mem_append_left _ h),fun z h => w z (List.mem_append_right _ h)⟩

theorem Rings.relay {R : Path A B} {a b : Site}
    (rings : Rings cell S r m n R.letters)
    (net : Network S) (part : Partitioned S)
    (hp : Thread cell S ∅ P.letters x u) (hq : Thread cell S ∅ Q.letters y v)
    (hr : Thread cell S ∅ R.letters a b)
    (hx : x ∈ square r) (hy : y ∈ square r)
    (hi : u ∉ square m) (ho : b ∉ square n) (he : v ∉ square n)
    (p : Conceals cell S keep r P.letters) (q : Conceals cell S keep r Q.letters)
    (w : Conceals cell S keep r R.letters) :
    ∃ P₂ Q₂ R₂, Relay cell keep P Q R P₂ Q₂ R₂ ∧ Near cell S n R₂.letters := by
  have first := shielded hp rings.center net part hx hi p w
  obtain ⟨P₁,R₁,z₁⟩ := exchange_iff.mpr first.exists_pivot
  have sides := rings.retain first z₁
  obtain ⟨f,g⟩ := hidden_after p w z₁
  have t₁ := (turned hp hr z₁).1
  have second := shielded hq sides.1 net part hy he q f
  obtain ⟨Q₁,P₂,z₂⟩ := exchange_iff.mpr second.exists_pivot
  have t₂ := (turned hq t₁ z₂).1
  have third := shielded t₂ sides.2 net part hy ho (hidden_after q f z₂).1 g
  obtain ⟨Q₂,R₂,z₃⟩ := exchange_iff.mpr third.exists_pivot
  exact ⟨_,_,_,⟨_,_,_,z₁,z₂,z₃⟩,third.near z₃⟩


end Planar
end Toth
