import Tuza.DuoReleased

/-! # Each expensive pair uses both members of a uniquely determined pair of sources -/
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

def DuoMates (C : ColorPlan G F) (a b : Sym2 V) :=
  ∃ d l, C.Calls a d ∧ C.Calls b l ∧ C.Paired d l

theorem DuoMates.symm (A : C.DuoMates a b) : C.DuoMates b a := by
  obtain ⟨_,_,ha,hb,hp⟩ := A
  exact ⟨_,_,hb,ha,hp.symm⟩

include h hi in
theorem DuoMates.unique (A : C.DuoMates a b) (B : C.DuoMates a q) : b = q := by
  obtain ⟨_,_,ha,hb,hp⟩ := A
  obtain ⟨_,_,ha',hq,hp'⟩ := B
  obtain rfl := ha.same_base ha' h.feasible
  obtain rfl := Paired.unique h.feasible hp hp'
  exact hb.same_input hq h.feasible hi

def CrossedPair (C : ColorPlan G F) (S : Edges V) : Prop :=
  ∃ e ∈ S, ∃ f ∈ S, e ≠ f ∧ ∃ r s, C.BaseKey e r ∧ C.BaseKey f s ∧ r ≠ s

def DuoCross (C : ColorPlan G F) (S : Edges V) (a : Sym2 V) : Prop :=
  ∃ b, C.DuoMates a b ∧ ∃ x ∈ a, ∃ y ∈ b, s(x,y) ∈ S

open RegularIndex
open scoped Classical
include h hi

theorem CrossedPair.crosses (hs : {S} ∈ F) (H : C.CrossedPair S) :
    2 ≤ ((releasedEdges C).filter (C.DuoCross S)).card := by
  obtain ⟨e,he,f,hf,hef,r,s,H,J,hne⟩ := H
  obtain ⟨a,d,r',hd,hk,hr,ht⟩ := H
  obtain ⟨b,l,s',hl,hk',hs',hu⟩ := J
  obtain ⟨P,hap⟩ := C.two_base_contacts_apart h hi hs he hf hef
    ht hu rfl rfl hd hl hr hs' hk hk' hne
  have hp : C.DuoMates a b := ⟨_,_,hd,hl,P⟩
  obtain ⟨x,hxa,hxe⟩ := common_vertex_in_triangle ht (by simp : a ∈ _) (by simp : e ∈ _)
  obtain ⟨y,hyb,hyf⟩ := common_vertex_in_triangle hu (by simp : b ∈ _) (by simp : f ∈ _)
  have hxy : x ≠ y := fun h => hap x hxa (h.symm ▸ hyb)
  have hm := triangle_ends ((h.feasible.valid _ hs).subset (mem_singleton_self _)) he hf hxe hyf hxy
  apply one_lt_card_iff.mpr
  exact ⟨a,b,mem_filter.mpr ⟨released_mem hd,b,hp,x,hxa,y,hyb,hm⟩,
    mem_filter.mpr ⟨released_mem hl,a,hp.symm,y,hyb,x,hxa,by rw [eq_swap]; exact hm⟩,
    fun hab => hap x hxa (hab ▸ hxa)⟩

end
end Tuza.ColorPlan
