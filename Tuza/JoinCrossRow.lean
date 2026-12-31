import Tuza.BookAcross
import Tuza.TurnRow

/-! # A book and two singles on a priority edge (§9.2, first exchange) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}
variable {δ : V}

include h in
theorem PriorityJoin.cross_row
    (J : C.PriorityJoin (tri u v x) (tri u w y) s(u,v) s(u,w) s(v,w))
    (hn : [u,v,w,x,y].Nodup) (hz : z ∉ [u,v,w,x,y])
    (hi : i ∈ books (F \ C.B)) (heq : i = {tri y z x,tri y z δ})
    (hv : ¬ OnGroup i v) (hr : s(v,z) ∉ extended G F) (he : s(v,z) ∈ G.edgeSet)
    (hc : C.Calls s(v,y) d) : False := by
  let D := ({{tri u v x},{tri u w y},i} : GroupFamily (Sym2 V))
  have hL := C.single_ordinary J.left
  have hR := C.single_ordinary J.right
  obtain ⟨him,hic⟩ := mem_filter.mp hi
  have hD : D ⊆ F \ C.B := insert_subset hL (insert_subset hR (singleton_subset_iff.mpr him))
  have h₁ : s(v,w) ∈ G.edgeSet := triangle_subset_edges G J.contact (by simp)
  have h₂ : s(w,y) ∈ tri u w y := by simp [tri]
  have h₃ : {s(w,y),s(v,y),s(v,w)} ∈ triangles G := by
    rw [← show tri y w v = {s(w,y),s(v,y),s(v,w)} by
      rw [book_sides,Sym2.eq_swap (a := y) (b := w),Sym2.eq_swap (a := y) (b := v),
        Sym2.eq_swap (a := w) (b := v)]]
    have hwy := triangle_subset_edges G ((h.feasible.valid _ J.right).subset
      (mem_singleton_self _)) h₂
    obtain ⟨p,hp,hvp,_⟩ := hc.source (show F \ C.B ⊆ F from sdiff_subset)
    exact triangle_mem G (show G.Adj w y from hwy).symm (show G.Adj v w from h₁).symm
      (h.feasible.support_edge (mem_filter.mp hp).1 (fixed_subset _ hvp))
  have hdin : d ∉ support i := by
    intro hd
    exact hc.ordinary_target h J.right h₂ (.inl J.outer) h₃ hi hd
      (z := y) (.inl (by simp)) (by rw [heq,on_pair]; simp)
  have hd : d ∉ occupied D := by
    have hd' := C.calls_free h.feasible hc
    have hS : d ∉ tri u v x := fun hh => hd' (mem_biUnion.mpr ⟨_,hL,by simpa using hh⟩)
    have hT : d ∉ tri u w y := fun hh => hd' (mem_biUnion.mpr ⟨_,hR,by simpa using hh⟩)
    simp [D,occupied,hS,hT,hdin]
  have hcost : score D + 1 < 13 := by
    have hle : D.card ≤ 3 := card_le_three
    have hbooks : (books D).card ≤ 1 := by
      refine (card_le_card (show books D ⊆ {i} from ?_)).trans (card_singleton _).le
      intro a ha
      obtain ⟨ha,hac⟩ := mem_filter.mp ha
      simp only [D,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|hh
      · simp at hac
      · simp at hac
      · exact mem_singleton.mpr hh
    unfold score
    omega

  have hδ : δ ∉ [u,v,w,x,y,z] := by
    have hm : s(y,δ) ∈ support i := by rw [heq]; simp [book_sides]
    have hd := (h.feasible.mono (show F \ C.B ⊆ F from sdiff_subset)).disjoint
      him hR (by rintro rfl; simp at hic)
    have hxδ : x ≠ δ := by
      rintro rfl
      simp [heq] at hic
    have hδ' := tri_distinct ((h.feasible.valid _ (mem_sdiff.mp him).1).subset
      (by rw [heq]; simp : tri y z δ ∈ i))
    have hn' : s(y,δ) ∉ tri u w y := by simpa using disjoint_left.mp hd hm
    rw [heq,on_pair] at hv
    simp only [List.mem_cons,List.not_mem_nil,book_sides,mem_insert,mem_singleton,Sym2.eq_iff] at hn' ⊢
    grind only
  have row := (((Replacement.book v w u y).join (Replacement.single u x y)).join
    (Replacement.single v x z)).join (Replacement.single y z δ)
  refine hc.turn_row h hD row ?_ hcost hd ?_
  · simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at hn hz hδ
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.nodup_nil,
      List.mem_cons,List.not_mem_nil,Sym2.eq_iff]
    grind only
  intro a ha
  have h₄ := J.outer
  have hfree : a = s(v,w) ∨ a = s(v,z) → a ∈ G.edgeSet ∧ a ∉ extended G F := by
    rintro (rfl|rfl)
    · exact ⟨h₁,h₄⟩
    · exact ⟨he,hr⟩
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at ha
  simp only [D,occupied,biUnion_insert,singleton_biUnion,support_singleton,heq,
    support_pair,mem_union,book_sides,mem_insert,mem_singleton]
  grind only [Sym2.eq_swap]

end Tuza.ColorPlan

