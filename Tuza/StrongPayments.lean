import Tuza.StrongIndex
import Tuza.RegularCorrection

/-! # Deterministic and cut payments of the strong singles -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Credits

def simpleEdges :=
  univ.biUnion fun i : X.simple => (X.entry i).erase (X.unused i)

def simplePay (c : V → Bool) := Cut.select G c X.simpleEdges false

include h
theorem simple_size : X.simpleEdges.card ≤ 2 * X.simple.card := by
  refine card_biUnion_le.trans ?_
  have hs (i : X.simple) : ((X.entry i).erase (X.unused i)).card = 2 := by
    rw [card_erase_of_mem (X.unused_data i).1]
    have H := triangles_triple G _ ((h.feasible.valid _ (X.entry_single i)).subset
      (mem_singleton_self _))
    exact congrArg (· - 1) H
  simp only [hs,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_comm,le_refl]

theorem simple_cost :
    (𝔼 c, ((X.simplePay c).card : ℝ)) ≤ X.simple.card := by
  have H := ((paid_select G X.simpleEdges false).mono (X.simple_size h)).real
  rw [Nat.cast_mul,Nat.cast_ofNat] at H
  unfold simplePay
  linarith

include hi
theorem simple_demand (hs : i ∈ X.simple) (A : C.Incidence (X.entry i) T e k) :
    e ∈ X.simpleEdges := by
  let j : X.simple := ⟨i,hs⟩
  refine mem_biUnion.mpr ⟨j,mem_univ _,mem_erase.mpr ⟨?_,A.2.2.1⟩⟩
  intro he
  exact ((X.unused_data j).2.exclusion h hi).2 ⟨k,he ▸ A.any⟩

theorem strong_repair (P : X.Plans) :
    ∃ R : Repairs G F, (∑ s, (1 - P.p s)) + X.freeSites.card ≤
      (R.omitEdges.card : ℝ) - R.buy.card := by
  let L := X.listsWith h hi (X.strong_selection h hi) (X.pays_free h) (X.free_disjoint h)
  refine ⟨L.repairs P,?_⟩
  have hn := L.net P
  rw [show L.otherOmit = X.freeOmit from rfl,show L.otherBuy = ∅ from rfl,
    X.free_count h,card_empty,Nat.cast_zero,sub_zero] at hn
  exact le_trans (add_le_add P.saving le_rfl) hn

variable (K : C.BlockKit) (A : X.Orders) (w : X.sites → Bool) (b : Bool)
    (π : Equiv.Perm (Sym2 V)) (c : V → Bool) (σ : C.B → Fin 3)

/-- Every remaining contact has an incidence outside the strong singles. -/
theorem after_strong (hc : C.Contact T) (ht : T ∈ triangles G)
    (hd : Disjoint T (X.protectedEdges K A w b π c σ ∪ X.simplePay c)) :
    ∃ i ∉ X.strong, ∃ e k, C.Incidence (X.entry i) T e k := by
  obtain ⟨S,hS,e,r,_,H⟩ := (ColorPlan.structural h hi).demand h.feasible ht hc
  obtain ⟨i,rfl⟩ := (X.mem _).mp hS
  obtain ⟨hr,hp⟩ := disjoint_union_right.mp hd
  have no (j) (hj : j ∉ X.sites) {f k} (D : C.Incidence (X.entry j) T f k) :
      j ∉ X.strong := by
    intro hj'
    have he := X.simple_demand h hi (mem_sdiff.mpr ⟨hj',hj⟩) D
    obtain ⟨_,_,_,hf,g,_,t,_,_,heq⟩ := D
    have hm : f ∈ T := by simp [heq]
    have hg := triangle_subset_edges G ht hm
    cases hq : Cut.same c f
    · exact disjoint_left.mp hp hm (paid_mem hg he hq)
    exact disjoint_left.mp hr hm (mem_union_left _ (mem_union_left _ (paid_mem hg hf hq)))
  by_cases hi' : i ∈ X.sites
  case neg => exact ⟨_,no i hi' H,e,r,H⟩
  let s : X.sites := ⟨i,hi'⟩
  obtain ⟨_,_,U,f,t,W,heq,hn,_⟩ := X.residual K A w b π c σ h hi (s := s) H hr
  obtain ⟨j,hj⟩ := (X.mem _).mp W.second
  have hj' : j ∉ X.sites := fun hj' => hn ⟨j,hj'⟩ hj.symm
  obtain ⟨k,hk⟩ := C.tag_of_red W.red
  have D : C.Incidence (X.entry j) T f k :=
    ⟨ht,hc,hj.symm ▸ W.right,C.single_edge_blue h.feasible W.second W.right,
     e,C.single_edge_blue h.feasible W.first W.left,t,W.red,hk,heq.trans (insert_comm _ _ _)⟩
  exact ⟨_,no j hj' D,f,k,D⟩

end
end Tuza.ColorPlan.RegularIndex
