module

public import Toth.Patch
public import Toth.Resampling
public import Toth.ClockMesh

/-! Compile a mesh of resampled edges within a frozen clock field. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Slots

open Readers Function

abbrev Part (s : ℝ) := ↥(Finset.range (pieces s))
abbrev Variable (s : ℝ) (J : Finset Edge) (n : ℕ) := Gate s J (Fin (n+1))
abbrev Assign (s : ℝ) (J : Finset Edge) (n : ℕ) := Variable s J n → Bool

variable (f : Edge → Site)

def play (w : List Edge) (a : Site) : Site :=
  w.foldl (fun x e => Equiv.swap e.1 (f e) x) a

theorem play_word (w : List Tick) : play f (w.map Prod.fst) = run f w := by
  funext a
  simp only [play,run,List.foldl_map]

variable {s : ℝ} {J : Finset Edge} {n : ℕ}

def bit (ω : Sample) (i : Part s) (b : Assign s J n) (a : Code n) : Bool :=
  if h : decode a ∈ J then b (i,⟨decode a,h⟩,(ofLex a).1)
  else bits (bin n) (ω i (decode a)) (ofLex a).1

def onPart (s : ℝ) (J : Finset Edge) (n : ℕ) (i : Part s) :=
  Finset.univ.filter fun g : Variable s J n => g.1 = i

def onCodes (s : ℝ) (J : Finset Edge) (i : Part s) (w : List (Code n)) :=
  (onPart s J n i).filter fun g => encode g.2.1.val g.2.2 ∈ w

def route (ω : Sample) (i : Part s) (w : List (Code n)) (b : Assign s J n) :=
  play f ((w.filter (bit ω i b)).map decode)

theorem encode_decode (a : Code n) : encode (decode a) (ofLex a).1 = a := rfl

theorem route_routing (s : ℝ) (J : Finset Edge) (ω : Sample) (i : Part s)
    (w : List (Code n)) (hn : w.Nodup) :
    Nonempty (Routing (onCodes s J i w) (route f ω i w)) := by
  induction w with
  | nil => exact ⟨Routing.const (π := id) bijective_id⟩
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.nodup_cons.mp hn
    obtain ⟨d⟩ := ih hw
    let p : Assign s J n → Site → Site := fun b =>
      if bit ω i b a then ⇑(Equiv.swap (decode a).1 (f (decode a))) else id
    have eq : route (J := J) f ω i (a::w) = fun b => route f ω i w b ∘ p b := by
      funext b x
      unfold route p
      cases he : bit ω i b a <;> simp [he,play]
    have sub : onCodes s J i w ⊆ onCodes s J i (a::w) := by
      intro g hg
      obtain ⟨hu,he⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨hu,List.mem_cons_of_mem _ he⟩
    rw [eq]
    by_cases h : decode a ∈ J
    · let g : Variable s J n := (i,⟨decode a,h⟩,(ofLex a).1)
      have e : p = fun b : Assign s J n =>
          if id (b g) then ⇑(Equiv.swap (decode a).1 (f (decode a))) else id := by
        funext b
        simp only [p,bit,h,↓reduceDIte,g,id]
      have hd : Disjoint {g} (onCodes s J i w) := by
        apply Finset.disjoint_singleton_left.mpr
        intro hg
        exact ha ((Finset.mem_filter.mp hg).2)
      have hm : g ∈ onCodes s J i (a::w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,.head _⟩
      rw [e]
      exact ⟨((Routing.one g _ _ id).thenDo d hd).weaken
        (Finset.union_subset (Finset.singleton_subset_iff.mpr hm) sub)⟩
    let r := if bits (bin n) (ω i (decode a)) (ofLex a).1 then
      ⇑(Equiv.swap (decode a).1 (f (decode a))) else id
    have he : p = fun _ => r := by simp [p,r,bit,h]
    have hr : Bijective r := by
      unfold r
      split
      · exact (Equiv.swap _ _).bijective
      exact bijective_id
    rw [he]
    exact ⟨((Routing.const (F := ∅) hr).thenDo d (by simp)).weaken (by simpa using sub)⟩

def full (F : Finset Edge) (n : ℕ) : Finset (Code n) :=
  Finset.univ.image fun p : ↥F × Fin (n+1) => encode p.1.val p.2

def switches (ω : Sample) (i : Part s) (F : Finset Edge) (b : Assign s J n) :=
  route f ω i ((full F n).sort (· ≤ ·)) b

theorem switches_routing (s : ℝ) (J F : Finset Edge) (n : ℕ) (ω : Sample) (i : Part s) :
    Nonempty (Routing (onPart s J n i) (switches f ω i F)) := by
  obtain ⟨d⟩ := route_routing f s J ω i _ (Finset.sort_nodup (full F n) (· ≤ ·))
  exact ⟨d.weaken (Finset.filter_subset _ _)⟩

theorem bit_input (s : ℝ) (J : Finset Edge) (n : ℕ) (ω ζ : Sample)
    (i : Part s) (e : Edge) (t : Fin (n+1)) :
    bit ω i (input s J (bin n) ζ) (encode e t) =
    bits (bin n) (replace J ω ζ i e) t := by
  by_cases h : e ∈ J <;> simp [bit,h,input,replace,encode,decode]

theorem switches_eq (s : ℝ) (J F : Finset Edge) (n : ℕ) (ω ζ : Sample)
    (i : Part s) :
    switches f ω i F (input s J (bin n) ζ) =
      play f (approx s F n (input s F (bin n) (replace J ω ζ)) i) := by
  let P := bit ω i (input s J (bin n) ζ)
  let K := (full F n).sort (· ≤ ·)
  have hk : (K.filter P).Pairwise (· ≤ ·) := (Finset.pairwise_sort _ _).filter _
  have e : meshSet s F n (input s F (bin n) (replace J ω ζ)) i = (K.filter P).toFinset := by
    ext a
    simp only [meshSet,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
      List.mem_toFinset,List.mem_filter,K,Finset.mem_sort,full]
    constructor
    · rintro ⟨⟨e,t⟩,hb,rfl⟩
      exact ⟨⟨(e,t),rfl⟩,(bit_input s J n ω ζ i e t).trans hb⟩
    rintro ⟨⟨⟨e,t⟩,rfl⟩,hb⟩
    exact ⟨(e,t),(bit_input s J n ω ζ i e t).symm.trans hb,rfl⟩
  rw [approx,e,(List.toFinset_sort _ ((Finset.sort_nodup _ _).filter _)).mpr hk]
  rfl

end Slots
end Toth
