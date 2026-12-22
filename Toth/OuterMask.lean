module

public import Toth.Rings
public import Toth.Escape

/-! A relay can ignore tiles next to the exterior as well as those deep in the interior. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Planar

open Wiring

variable {A B C : Type*} {cell : A → C} {S : C → Set Site} {keep : A → Bool}
  {r n m : ℕ} {p q l s t : List A} {a b : A} {x y u v : Site} {H U V : Set Site}
  {P Q F G : Path A B}


def hidden (r n : ℕ) := {z : Site | z ∈ square r ∨ z ∉ square n}

def Exposed (cell : A → C) (S : C → Set Site) (keep : A → Bool) (r n : ℕ)
    (l : List A) : Prop := ∀ z ∈ l, keep z = false → S (cell z) ⊆ hidden r n

theorem Exposed.weaken (h : Exposed cell S keep r n p) (t : m ≤ n) :
    Exposed cell S keep r m p :=
  fun z a b _ e => (h z a b e).imp id fun l u => l (Trace.square_mono t u)

theorem Exposed.mem (e : Exposed cell S keep r n p)
    (h : x ∈ touched cell S p) (hx : x ∉ square r) (hn : x ∈ square n) :
    x ∈ touched cell S (p.filter keep) := by
  obtain ⟨u,hu,t⟩ := h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have i : keep v = true := Bool.eq_true_of_not_eq_false
    (fun k => (e v hv k t).elim hx (fun l => l hn))
  exact ⟨_,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,i⟩,rfl⟩,t⟩

theorem middle_hit (h : Thread cell S ∅ p x y)
    (f : Rim (touched cell S q) r n) (net : Network S) (part : Partitioned S)
    (e : x ∈ square r) (t : y ∉ square n)
    (hf : Exposed cell S keep r n p) (hg : Exposed cell S keep r n q) :
    Early cell S (p.filter keep) (q.filter keep) n := by
  obtain ⟨w,hw⟩ := erases_exists cell (p.filter keep)
  have a := (h.hide net (empty_subset _) hf).erase hw
  have j {l : List A} {b : Site} (hl : Thread cell S (hidden r n) l x b)
      (k : Clear cell l (q.filter keep)) : b ∈ square n := by
    by_contra out
    let V := hidden r n ∪ touched cell S l
    have g := hl.walk net (V := V) (fun _ hz => .inl hz) (fun _ hz => .inr hz)
      (.inl (.inl e)) (.inl (.inr out))
    obtain ⟨z,⟨⟨hz,hn⟩,hr⟩,u⟩ := f.blocks e out g
    rcases u with (s|s)|s
    · contradiction
    · exact s hn
    exact Set.disjoint_left.mp (k.disjoint part) s (hg.mem hz hr hn)
  refine ⟨w,hw,fun h => t (j a h),?_⟩
  rintro l i t rfl k
  obtain ⟨b,hb,d⟩ := a.cut
  exact ⟨b,hb,j d k⟩

theorem exposed_after (h : Exposed cell S keep r n P.letters)
    (k : Exposed cell S keep r n Q.letters) (e : Exchange cell keep P Q F G) :
    Exposed cell S keep r n F.letters ∧ Exposed cell S keep r n G.letters := by
  have w : Exposed cell S keep r n (F.letters ++ G.letters) := by
    intro z hz
    exact (List.mem_append.mp (e.perm.mem_iff.mpr hz)).elim (h _) (k _)
  exact ⟨fun z h => w z (List.mem_append_left _ h),fun z h => w z (List.mem_append_right _ h)⟩

theorem Rings.annular {R : Path A B} {a b : Site}
    (le : m ≤ n) (rings : Rings cell S r m n R.letters)
    (net : Network S) (part : Partitioned S)
    (hp : Thread cell S ∅ P.letters x u) (hq : Thread cell S ∅ Q.letters y v)
    (hr : Thread cell S ∅ R.letters a b)
    (hx : x ∈ square r) (hy : y ∈ square r)
    (hi : u ∉ square m) (ho : b ∉ square n) (he : v ∉ square n)
    (p : Exposed cell S keep r n P.letters) (q : Exposed cell S keep r n Q.letters)
    (w : Exposed cell S keep r n R.letters) :
    ∃ P₂ Q₂ R₂, Relay cell keep P Q R P₂ Q₂ R₂ ∧ Near cell S n R₂.letters := by
  have first := middle_hit hp rings.center net part hx hi (p.weaken le) (w.weaken le)
  obtain ⟨P₁,R₁,z₁⟩ := exchange_iff.mpr first.exists_pivot
  have sides := rings.retain first z₁
  obtain ⟨f,g⟩ := exposed_after p w z₁
  have t₁ := (turned hp hr z₁).1
  have second := middle_hit hq sides.1 net part hy he q f
  obtain ⟨Q₁,P₂,z₂⟩ := exchange_iff.mpr second.exists_pivot
  have t₂ := (turned hq t₁ z₂).1
  have third := middle_hit t₂ sides.2 net part hy ho (exposed_after q f z₂).1 g
  obtain ⟨Q₂,R₂,z₃⟩ := exchange_iff.mpr third.exists_pivot
  exact ⟨_,_,_,⟨_,_,_,z₁,z₂,z₃⟩,third.near z₃⟩


end Planar
end Toth
