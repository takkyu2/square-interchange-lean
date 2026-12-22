module

public import Toth.Panel

/-! A surviving strand exchanges the destinations of two ports without changing any others. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Panel

variable {S : Type*} {f g : Equiv.Perm S} {U : Set S} {x y a z u v : S}

/-- The two swaps give a 3-cycle, or one transposition for a closed carrier. -/
def splice (a z v : S) := (Equiv.swap z v).trans (Equiv.swap a z)

def wire (f : Equiv.Perm S) (x y z : S) :=
  ((splice (f x) z (f z)).trans (Equiv.swap y z)).trans f

theorem splice_left (haz : a ≠ z) (hav : a ≠ v) : splice a z v a = z := by
  rw [splice,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne haz hav,Equiv.swap_apply_left]

theorem splice_last (a z v : S) : splice a z v v = a := by simp [splice]

theorem splice_middle (hav : a ≠ v) (hzv : z ≠ v) : splice a z v z = v := by
  simp [splice,Equiv.swap_apply_of_ne_of_ne hav.symm hzv.symm]

theorem splice_rest {b : S} (ha : b ≠ a) (hz : b ≠ z) (hv : b ≠ v) : splice a z v b = b := by
  rw [splice,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hz hv,
    Equiv.swap_apply_of_ne_of_ne ha hz]

structure Carrier (f : Equiv.Perm S) (U : Set S) (x y z : S) : Prop where
  first : x ∈ U
  second : y ∈ U
  diff : x ≠ y
  site : f x ∉ U
  inside : z ∉ U
  survives : f z ∉ U
  separate : f x ≠ z

variable (h : Carrier f U x y z)
include h

theorem Carrier.xz : x ≠ z := fun e => h.inside (e ▸ h.first)
theorem Carrier.yz : y ≠ z := fun e => h.inside (e ▸ h.second)
theorem Carrier.different : f x ≠ f z := f.injective.ne h.xz

theorem Carrier.port_step {w : S} (hw : w ∈ U) :
    wire f x y z w = if w = y then f z else f w := by
  have a : w ≠ f x := fun e => h.site (e ▸ hw)
  have b : w ≠ z := fun e => h.inside (e ▸ hw)
  have c : w ≠ f z := fun e => h.survives (e ▸ hw)
  rw [wire,Equiv.trans_apply,Equiv.trans_apply,splice_rest a b c]
  split
  next e => rw [e,Equiv.swap_apply_left]
  next e => rw [Equiv.swap_apply_of_ne_of_ne e b]

theorem Carrier.paint :
    let r := fun w => if w = f x then exitAt f U y
      else if w = f z then exitAt f U x else tint f U w
    Paints (wire f x y z) U r := by
  intro r
  have eq {w : S} (nx : w ≠ x) (nz : w ≠ z) : r (f w) = tint f U (f w) := by
    simp [r,nx,nz]
  refine ⟨fun w hw => ?_,fun w hw => ?_⟩
  · have a : w ≠ f x := fun e => h.site (e ▸ hw)
    have c : w ≠ f z := fun e => h.survives (e ▸ hw)
    simp [r,a,c,(Hit.stop (f := f) hw).tint_eq]
  have nx : w ≠ x := fun e => hw (e.symm ▸ h.first)
  have ny : w ≠ y := fun e => hw (e.symm ▸ h.second)
  have na : f x ≠ y := fun e => h.site (e.symm ▸ h.second)
  have nv : f z ≠ y := fun e => h.survives (e.symm ▸ h.second)
  rw [wire,Equiv.trans_apply,Equiv.trans_apply]
  by_cases e : w = f x
  · rw [e,splice_left h.separate h.different,Equiv.swap_apply_right,eq h.diff.symm h.yz]
    simp [r,exitAt]
  by_cases c : w = f z
  · rw [c,splice_last,Equiv.swap_apply_of_ne_of_ne na h.separate,eq (show f x ≠ x from fun t => h.site (t.symm ▸ h.first)) h.separate]
    simp [r,h.different.symm,exitAt,tint_out f h.site]
  by_cases d : w = z
  · subst w
    rw [splice_middle h.different c,Equiv.swap_apply_of_ne_of_ne nv (Ne.symm c),
      eq (show f z ≠ x from fun t => h.survives (t.symm ▸ h.first)) (Ne.symm c)]
    simp only [r,ite_eq_right e,ite_eq_right c]
    exact (tint_out f hw).trans (tint_out f h.survives)
  rw [splice_rest e d c,Equiv.swap_apply_of_ne_of_ne ny d,eq nx d]
  simp only [r,ite_eq_right e,ite_eq_right c]
  exact tint_out f hw

theorem Carrier.exchange [Finite S] {w : S} (hw : w ∈ U) :
    exitAt (wire f x y z) U w = exitAt f U (Equiv.swap x y w) := by
  rw [h.paint.exit_eq hw,h.port_step hw]
  by_cases hy : w = y
  · subst w; simp [h.different.symm]
  by_cases hx : w = x
  · subst w; simp [hy]
  simp [hy,hx,Equiv.swap_apply_of_ne_of_ne hx hy,
    show w ≠ z from fun e => h.inside (e ▸ hw),exitAt]

omit h


theorem lift_swap (p : Equiv.Perm S) (a b : S) :
    p.trans (Equiv.swap (p a) (p b)) = (Equiv.swap a b).trans p := by
  ext z
  by_cases ha : z = a
  · simp [ha]
  by_cases hb : z = b
  · simp [hb]
  simp [Equiv.swap_apply_of_ne_of_ne ha hb,
    Equiv.swap_apply_of_ne_of_ne (p.injective.ne ha) (p.injective.ne hb)]

/-- The two changes can be placed at two different sections of the time circle. -/
theorem sections [Finite S] (p q : Equiv.Perm S)
    (c : Carrier (p.trans q) U x y z) {w : S} (hw : w ∈ U) :
    let r := splice (q (p x)) z (q (p z))
    let t := Equiv.swap (p y) (p z)
    exitAt (r.trans ((p.trans t).trans q)) U w =
      exitAt (p.trans q) U (Equiv.swap x y w) := by
  intro r t
  unfold t
  rw [lift_swap]
  exact c.exchange hw

/-- Pigeonhole argument at the initial section. The count of forbidden
ports is independent of the number of internal clock rings. -/
theorem available [Fintype S] (p : Equiv.Perm S) (V : Finset S)
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) (ha : p x ∉ V)
    (enough : 2 * V.card + 1 < Fintype.card S) :
    ∃ z, Carrier p (V : Set S) x y z := by
  let B := insert (p x) (V ∪ V.image p.symm)
  have hb : B.card ≤ 2 * V.card + 1 := by
    apply (Finset.card_insert_le ..).trans
    have he := Finset.card_union_le V (V.image p.symm)
    rw [Finset.card_image_of_injective _ p.symm.injective] at he
    omega
  obtain ⟨z,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show B.card < Finset.univ.card by simpa using hb.trans_lt enough)
  have n : z ∉ B := hz.2
  simp only [B,Finset.mem_insert,Finset.mem_union,Finset.mem_image,not_or] at n
  exact ⟨z,hx,hy,hxy,ha,n.2.1,fun h => n.2.2 ⟨p z,h,p.symm_apply_apply z⟩,Ne.symm n.1⟩


def Split (p q : Equiv.Perm S) (U : Set S) : Prop :=
  ∀ t ∈ U, p t = t ∨ q t = t

theorem Split.indoor (h : Split f g U) (hz : z ∉ U) (h' : g (f z) ∉ U) : f z ∉ U := by
  intro e
  rcases h _ e with he|he
  · exact hz (f.injective he ▸ e)
  exact h' (he.symm ▸ e)

theorem Split.rotate [Finite S] (h : Split f g U) (hx : x ∈ U) :
    exitAt (f.trans g) U x = exitAt (g.trans f) U x := by
  let r := fun w => if w ∈ U then some w else tint (f.trans g) U (g w)
  have a (w : S) (n : w ∉ U) : r (f w) = tint (f.trans g) U w := by
    rw [tint_out _ n,Equiv.trans_apply]
    by_cases d : f w ∈ U
    · have e := (h _ d).resolve_left fun t => n (f.injective t ▸ d)
      simp [r,d,e,(painted (f.trans g) U).1 _ d]
    simp [r,d]
  have b : Paints (g.trans f) U r := by
    refine ⟨fun w hw => by simp [r,hw],fun w hw => ?_⟩
    rw [Equiv.trans_apply]
    by_cases d : g w ∈ U
    · have e := (h _ d).resolve_right fun t => hw (g.injective t ▸ d)
      simp [r,hw,d,e,(painted (f.trans g) U).1 _ d]
    rw [a _ d,show r w = _ from ite_eq_right hw]
  rw [b.exit_eq hx,Equiv.trans_apply,exitAt,Equiv.trans_apply]
  rcases h x hx with k|k
  · rw [k]
    by_cases d : g x ∈ U
    · have e : f (g x) = g x := (h _ d).elim id fun t => by rw [g.injective t,k]
      rw [e,(painted _ _).1 _ d]
      exact (ite_eq_left d).symm
    exact (a _ d).symm
  rw [k]
  by_cases d : f x ∈ U
  · have e : g (f x) = f x := (h _ d).elim (fun t => by rw [f.injective t,k]) id
    rw [e,(painted _ _).1 _ d]
    exact (ite_eq_left d).symm
  exact (ite_eq_right d).symm

theorem same_section [Finite S] (f : Equiv.Perm S) (ha : f x ∉ U) (hb : f y ∉ U)
    (hw : z ∈ U) (hx : x ∈ U) (hy : y ∈ U) :
    exitAt ((Equiv.swap (f x) (f y)).trans f) U z = exitAt f U (Equiv.swap x y z) := by
  have hp (w : S) (h : w ∈ U) : Equiv.swap (f x) (f y) w = w :=
    Equiv.swap_apply_of_ne_of_ne (fun e => ha (e ▸ h)) (fun e => hb (e ▸ h))
  rw [← rotate f _ hp hw,lift_swap]
  exact on_ports f _ (fun w h => Equiv.swap_apply_of_ne_of_ne
    (fun e => h (e.symm ▸ hx)) (fun e => h (e.symm ▸ hy))) hw

end Panel
end Toth
