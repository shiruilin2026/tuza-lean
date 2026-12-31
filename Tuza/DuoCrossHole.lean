import Tuza.DuoCrossPrice

/-! # A released cross edge lowers the number of possible owners from four to three -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}


open RegularIndex
open scoped Classical

def DuoHole (C : ColorPlan G F) (a : Sym2 V) : Prop :=
  ∃ b, C.DuoMates a b ∧ ∃ x ∈ a, ∃ u ∈ b, s(x,u) ∈ bases (F \ C.B)

include h hi in
theorem DuoExpensive.holes (H : C.DuoExpensive S) :
    C.CrossedPair S ∧
      2 ≤ ((releasedEdges C).filter fun a => C.DuoCross S a ∧ C.DuoHole a).card := by
  obtain ⟨e,f,g,r,s,A,_,he,hf,_,_,hp⟩ := H
  obtain ⟨α,x,y,u,v,rfl,rfl,rfl,rfl,W⟩ := A.triple_form h hi he.ge hf.ge hp
  have hn : s(α,v) ≠ s(α,u) := by
    rw [ne_eq,Sym2.eq_iff]
    have := W.ne
    grind only
  refine ⟨⟨_,A.left,_,A.right,A.ef,_,_,(W.xv.duo_option h.feasible).2,
    (W.yu.duo_option h.feasible).2,hn⟩,?_⟩
  obtain ⟨d,hd⟩ := W.xv.base
  obtain ⟨l,hl⟩ := W.yu.base
  have ht := (C.mem_baseTriangles.mp (mem_exteriorBases.mp (W.xv.duo_member h)).1).1
  have hu := (C.mem_baseTriangles.mp (mem_exteriorBases.mp (W.yu.duo_member h)).1).1
  obtain ⟨P,hap⟩ := C.two_base_contacts_apart h hi W.single A.left A.right A.ef ht hu rfl rfl
    hd hl (.inl W.xv.red.rev.out) (.inl W.yu.red.rev.out) (.inl ⟨W.xv.red.rev.out,rfl⟩)
    (.inl ⟨W.yu.red.rev.out,rfl⟩) hn
  have M : C.DuoMates s(x,v) s(y,u) := ⟨_,_,hd,hl,P⟩
  have hx : s(x,u) ∈ bases (F \ C.B) := by
    obtain ⟨_,b,hb,hx,_⟩ := W.xu.base
    exact mem_biUnion.mpr ⟨b,C.ordinary hb,hx⟩
  have hm : s(x,y) ∈ tri α x y := by simp [tri]
  apply one_lt_card_iff.mpr
  refine ⟨_,_,mem_filter.mpr ⟨released_mem hd,⟨_,M,x,by simp,y,by simp,hm⟩,
    _,M,x,by simp,u,by simp,hx⟩,
    mem_filter.mpr ⟨released_mem hl,⟨_,M.symm,y,by simp,x,by simp,by rw [eq_swap]; exact hm⟩,
    _,M.symm,u,by simp,x,by simp,by rw [eq_swap]; exact hx⟩,?_⟩
  exact fun he => hap x (by simp) (he ▸ (by simp : x ∈ s(x,v)))

namespace RegularIndex
variable (X : C.RegularIndex)
include h hi

theorem crossed_three (a : Sym2 V) (H : C.DuoHole a) : (X.crossedOn a).card ≤ 3 := by
  obtain ⟨b,H,x,hx,u,hu,hxu⟩ := H
  let owners (z : V × V) := (X.crossedOn a).filter fun j => s(z.1,z.2) ∈ X.entry j
  let A := a.toFinset ×ˢ b.toFinset
  have hsub : X.crossedOn a ⊆ (A.erase (x,u)).biUnion owners := by
    intro j hj
    obtain ⟨_,b',J,z,hz,w,hw,hs⟩ := X.crossed_description hj
    obtain rfl := H.unique h hi J
    have hn : (z,w) ≠ (x,u) := by
      rintro he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact (mem_sdiff.mp (C.single_nonbase h.feasible (X.entry_single j) hs)).2 hxu
    exact mem_biUnion.mpr ⟨(z,w),mem_erase.mpr ⟨hn,mem_product.mpr
      ⟨by simpa using hz,by simpa using hw⟩⟩,mem_filter.mpr ⟨hj,hs⟩⟩
  have bound (u : Sym2 V) : u.toFinset.card ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide
  have hh : (A.erase (x,u)).card ≤ 3 := by
    rw [card_erase_of_mem (show (x,u) ∈ A from mem_product.mpr ⟨by simpa using hx,by simpa using hu⟩)]
    have hm : A.card ≤ 4 := by
      unfold A
      rw [card_product]
      exact Nat.mul_le_mul (bound a) (bound b)
    omega
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hm : (∑ z ∈ A.erase (x,u), (owners z).card) ≤ ∑ _z ∈ A.erase (x,u), 1 :=
    sum_le_sum fun z _ => X.crossed_same h a s(z.1,z.2)
  simpa using hm.trans (show (∑ _z ∈ A.erase (x,u), 1) ≤ 3 by simpa using hh)

end RegularIndex
end
end Tuza.ColorPlan
