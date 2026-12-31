import Tuza.DuoProbe

/-! # Paying two singleton lists with the same basic red (§21) -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}


theorem BlockKit.TailCost.home_at {z : ℚ} (H : K.TailCost S S z) : K.HomeCost S z := by
  obtain ⟨A,ha,hp⟩ := H
  exact ⟨A,fun c σ T e k I _ => ha c σ T e k I.2.2.1 I,hp⟩

include h in
theorem no_exterior_full (hs : {S} ∈ F) (he : e ∈ S)
    (ha : C.fullTriangles e = C.basicTriangles e) : C.exteriorBases e = ∅ := by
  have hno : C.exteriorOptions e = ∅ := by
    apply eq_empty_of_forall_notMem
    intro k hk
    have hh := mem_exteriorOptions.mp hk
    obtain ⟨a,d,ha',ht⟩ := hh.triangle
    have hx := C.mem_fullTriangles.mpr ⟨ht,a,ha'.blue h.feasible,_,.inl hh.1,rfl⟩
    rw [ha] at hx
    obtain ⟨_,p,hp,r,hr,heq⟩ := C.mem_basicTriangles.mp hx
    have he' : r ∈ ({e,a,k} : Edges V) := by rw [heq]; simp
    rw [mem_insert,mem_insert,mem_singleton] at he'
    rcases he' with rfl|rfl|rfl
    · exact hr (mem_union_left _ (IsFeasible.single_sub hs he))
    · exact hr (mem_union_left _ (in_old_support (core_subset _ ha'.base_core)))
    have ht' : {e,p,r} ∈ triangles G := by rw [←heq]; exact ht
    exact C.basic_not_base h hs he ⟨hr,p,hp,ht'⟩ hh.2
  apply card_eq_zero.mp
  rw [←card_exteriorOptions hs he,hno,card_empty]

namespace ShortDuo
variable (D : C.ShortDuo S e f g r r) (K : C.BlockKit)
include D h hi

theorem shared_tickets (H : C.ExteriorOption g k) (A : C.BaseKey e a) :
    K.DuoOutcome S := by
  obtain ⟨_,hf,hp⟩ := D.shared_total h hi K H A
  have he : C.OnlySingles S e := fun _ ht => D.basic_common h H ht
  have hF : C.OnlySingles S f := fun _ ht => D.swap.basic_common h H ht
  have hh := (all_lights D.single D.left (he.free h.feasible D.single D.left)).union
    (all_lights D.single D.third D.gap_free)
  have ho : ∀ p ∈ S, C.exteriorBases p ⊆ C.exteriorBases e ∪ C.exteriorBases g := by
    intro p hm
    rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact subset_union_left
    · rw [no_exterior_full h D.single D.right hf]
      exact empty_subset _
    exact subset_union_right
  let n := (C.exteriorOptions e).card + (C.exteriorOptions g).card
  let o : Offer := if n = 4 then .doubled else .dispensableX
  refine D.duo_both h hp.home_at hh he hF ho o ?_ ?_
  · unfold o
    split
    · rename_i h4
      have ho' := D.four_options h hi H A (le_of_eq h4.symm)
      have hS := (h.feasible.valid _ D.single).subset (mem_singleton_self _)
      have heq : S = {e,g,f} := (D.different_face h).trans (by rw [pair_comm])
      obtain ⟨α,x,y,rfl,rfl,rfl,rfl⟩ := named_contact hS heq
      obtain ⟨u,v,M⟩ := DoubleOption.of_two h.feasible D.single ho'
      exact .inr ⟨rfl,α,x,y,u,v,rfl,M⟩
    exact .inl (by decide +kernel)
  unfold pairedDebit o n
  rw [Nat.cast_add]
  split <;> linarith

end ShortDuo
end
end Tuza.ColorPlan
