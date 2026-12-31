import Tuza.DuoSameGuard

/-! # Payment with a single exterior option on the third demand -/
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


namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

include h hi

theorem duo_one_common (A : C.ShortDuo (X.entry i) e f g r r)
    (H : C.ExteriorOption g k)
    (he : (C.exteriorOptions e).card = 0)
    (hg : (C.exteriorOptions g).card ≤ 1)
    (hf : C.fullTriangles f = C.basicTriangles f) :
    X.MarkClaim K P D L i 86 := by
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,E⟩ := A.second.basic.primary
  have hu := (card_le_card (A.third_option h H (A.old_ne h H.2))).trans (card_union_le _ _)
  rw [A.count_first] at hu
  have hx := at_most_two h hi A.single A.left A.third A.eg H.2
  have ht : (C.fullTriangles f).card ≤ 1 := by rw [hf,A.swap.count_first]
  have hT := (K.by_length h.feasible A.single A.left (show _ ≤ 3 by omega)).union
    ((K.by_length h.feasible A.single A.right ht).union
      (K.one_demand (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.third))))
  have hh : K.TailCost (X.entry i) (X.entry i) (209/4) := by
    apply hT.all _ (by decide +kernel)
    intro T d t I
    have hm := I.2.2.1
    rwa [A.different_face h,mem_insert,mem_insert,mem_singleton] at hm
  have hL := all_lights A.single A.third A.gap_free
  have hplan : K.DuoPlan (X.entry i) (bothRequests {e,p,r} {f,q,r}) 27 := by
    refine BlockKit.DuoPlan.lights (z := 0) h.feasible A.single hh.home_at hL (fun _ => ∅)
      (.const _) (by simp) ?_ ?_
    · intro σ c T d k I _ hn _
      have hm := I.2.2.1
      rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl
      · exact .inr (.inl ⟨rfl,A.swap.duo_right h.feasible I hn B
          ((card_exteriorOptions A.single A.left).symm.trans he)⟩)
      · exact .inr (.inr ⟨rfl,E.singleton A.swap.count_first (hf ▸ I.full)⟩)
      exact .inl (A.duo_gap h.feasible I hn)
    have hm := (Nat.cast_le (α := ℚ)).mpr hg
    rw [Nat.cast_one] at hm
    linarith only [hm]
  exact X.duo_finish_at K P D L hplan (X.duo_joint_direct K P D L
    ⟨_,_,B.payment h E A.single A.left A.right A.ef⟩) (by norm_num)

end RegularIndex
end
end Tuza.ColorPlan
