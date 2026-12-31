import Tuza.MultipleToll

/-! # Geometric restrictions on transfers to multiple sites (§16) -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}



def MultipleDemand (C : ColorPlan G F) (S : Edges V) (f : Sym2 V) :=
  ∃ e, C.DoubleLinked S f e ∨ ∀ t, C.MultipleHigh S f e t

def TransferAt (C : ColorPlan G F) (S T : Edges V) :=
  ∃ W f g t, C.MultipleDemand W f ∧ C.PriorityJoin W S f g t ∧ T = {f,g,t}

include h hinj in
theorem MultipleDemand.force_red (H : C.MultipleDemand S f) (J : C.PriorityJoin S T f g t)
    (hk : k ∈ T) (hkg : k ≠ g) (B : C.ExteriorOption k r) : r = t := by
  obtain ⟨a,d,Z⟩ := B.side hk hkg
  obtain ⟨e,H|H⟩ := H
  · exact H.book_red h hinj J Z.contact (.inr ⟨_,Z.call⟩)
  exact (H t).book_red h hinj J Z.contact B.1 (.inr ⟨_,Z.call⟩)

include h in
theorem TransferAt.partner (H : C.TransferAt S T) : SinglePartner F S T := by
  obtain ⟨W,f,g,t,_,J,rfl⟩ := H
  exact ⟨W,J.left,fun he => disjoint_left.mp (J.separate h.feasible) J.first (he ▸ J.first),
    not_disjoint_iff.mpr ⟨_,by simp,J.first⟩⟩

namespace MultipleLengths
variable (A : C.MultipleLengths u v x)
include A h hinj

theorem sending_zero (H : C.TransferAt (tri u v x) T) :
    (C.exteriorBases s(v,x)).card = 0 := by
  obtain ⟨W,f,g,t,H,J,rfl⟩ := H
  obtain ⟨hf,he,hd⟩ := A.arms h
  have hg : g = s(v,x) ∨ g = s(u,x) := by
    have hu := J.second
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at hu
    refine (hu.resolve_left ?_).symm
    intro hq
    have hb := C.mem_basicTriangles.mpr ⟨J.flip.contact,_,C.single_nonbase h.feasible J.left J.first,
      _,J.outer,rfl⟩
    rw [hq,A.gap] at hb
    exact notMem_empty _ hb
  rw [←card_exteriorOptions A.single hf]
  by_contra! hn
  obtain ⟨r,hr⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  have hm := mem_exteriorOptions.mp (A.shared_options h hinj hr)
  have hl := mem_exteriorOptions.mp hr
  rcases hg with rfl|rfl
  · obtain rfl := H.force_red h hinj J he hd hm
    exact hl.not_join h J.flip
  obtain rfl := H.force_red h hinj J hf hd.symm hl
  exact hm.not_join h J.flip

theorem sending_short (hy : 2 ≤ (C.exteriorBases s(u,x)).card)
    (ht : T ∈ C.basicTriangles s(v,x)) (H : C.TransferAt (tri u v x) T) : False := by
  obtain ⟨W,f,g,t,H,J,rfl⟩ := H
  obtain ⟨hf,he,hd⟩ := A.arms h
  have hg : g = s(v,x) := by
    obtain ⟨_,_,_,_,_,ht⟩ := C.mem_basicTriangles.mp ht
    have hu : s(v,x) ∈ ({f,g,t} : Edges V) := by rw [ht]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hu
    exact ((hu.resolve_left (fun hh => disjoint_left.mp (J.separate h.feasible) J.first (hh ▸ hf))).resolve_right
      (ne_of_mem_of_not_mem (mem_union_left _ (IsFeasible.single_sub A.single hf)) J.outer)).symm
  subst g
  rw [←card_exteriorOptions A.single he] at hy
  obtain ⟨r,hr,hne⟩ := (option_two hy).avoid t
  exact hne (H.force_red h hinj J he hd hr)

omit hinj in
theorem disputed_spoke (B : C.Primary s(u,x) p r) (hb : C.OrdinarySpoke p)
    (ht : T ∈ C.basicTriangles s(u,x)) (H : C.TransferAt (tri u v x) T) : False := by
  obtain rfl := B.singleton A.short ht
  obtain ⟨S,hs,hn,hm⟩ := H.partner h
  obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp hm
  rw [mem_insert,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · have hd := h.feasible.disjoint hs A.single (fun h => hn (singleton_injective h))
    change Disjoint (support {S}) (support {tri u v x}) at hd
    rw [support_singleton,support_singleton] at hd
    exact disjoint_left.mp hd ha' (A.arms h).2.1
  · exact hb.off_single hs ha'
  exact B.outer (mem_union_left _ (IsFeasible.single_sub hs ha'))

end MultipleLengths
end
end Tuza.ColorPlan
