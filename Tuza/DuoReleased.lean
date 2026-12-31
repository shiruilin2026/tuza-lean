import Tuza.DuoReduced
import Tuza.BaseAllowance

/-! # Two singleton lists when the released bases have been purchased -/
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

variable {p' q' : ℝ} {U W' : Bool → Edges V → Prop}

theorem duo_uncovered (H : X.PartialBill K P D L i U p')
    (hu : ∀ b σ c T e k, C.Incidence (X.entry i) T e k →
      ¬K.secured b σ c T → W' b T → U b T) (hp : p' ≤ q') :
    X.PartialBill K P D L i W' q' := by
  obtain ⟨Q,A,hA,hc⟩ := H
  exact ⟨Q,A,hA.trans hp,fun w b σ c s T e k I hd hn hs hw =>
    hc w b σ c s T e k I hd hn hs (hu b σ c T e k I hn hw)⟩

theorem duo_pair_both (A : C.PayTogether T R r) :
    X.PartialBill K P D L i (fun _ W => W = T ∨ W = R) (87/2) := by
  obtain ⟨E,F',H⟩ := A
  let Y := noneAllowed (ContactIndex V)
  refine ⟨X.noRequests,fun _ => cancelPair Y Y E F' r,?_,?_⟩
  · have hh := (Rat.cast_le (K:=ℝ)).mpr (H.rates.full (ContactIndex V) r)
    rw [X.no_orders P,Fintype.expect_const,zero_add]
    simpa only [Y,Rat.cast_div,Rat.cast_ofNat] using hh
  intro w b σ c s W a k I _ hn hs hh
  have hc := H.protects Y Y K b σ c s
  rcases hh with rfl|rfl
  · exact False.elim (hc.1 hn hs)
  exact False.elim (hc.2 hn hs)

include h

theorem duo_tail_only (he : e ∈ X.entry i) :
    X.PartialBill K P D L i (fun b T => b = false ∧ e ∈ T) 22 := by
  refine ⟨X.noRequests,fun _ => tailDemand (ContactIndex V) e,?_,?_⟩
  · rw [X.no_orders P,Fintype.expect_const,tailDemand_bill _ (h.feasible.occupied_edges
      (IsFeasible.single_sub (X.entry_single i) he))]
    norm_num
  rintro _ b σ c s T _ _ _ _ hn hs ⟨rfl,ht⟩
  have hc : crossing e c := Bool.eq_false_iff.mpr (fun h' => hn ⟨e,ht,.inl
    ⟨C.single_edge_blue h.feasible (X.entry_single i) he,h'⟩⟩)
  exact False.elim (disjoint_left.mp hs ht (mem_buy ⟨rfl,hc⟩))

theorem duo_released_pair (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g ⊆ C.baseTriangles g) :
    X.PartialBill K P D L i (fun _ T => ¬∃ a ∈ releasedEdges C, a ∈ T) 80 := by
  obtain ⟨p,E⟩ := A.first.basic.primary
  obtain ⟨q,H⟩ := A.second.basic.primary
  have ht := X.join_bill K P D L (X.duo_tail_only h K P D L A.left) (X.duo_tail_only h K P D L A.right)
  have hh := X.join_bill K P D L (X.duo_any_full h K P D L E.basic A.left)
    (X.duo_any_full h K P D L H.basic A.right)
  refine X.duo_uncovered K P D L (X.join_bill K P D L ht hh) ?_ (by norm_num)
  intro b σ c T t k I hn hT
  have hm := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · cases b
    · exact .inl (.inl ⟨rfl,I.demand_mem⟩)
    exact .inr (.inl ⟨rfl,(A.duo_old h.feasible I hn E).resolve_right
      (fun hp => hT (released_hit (mem_exteriorBases.mp hp).1))⟩)
  · cases b
    · exact .inl (.inr ⟨rfl,I.demand_mem⟩)
    exact .inr (.inr ⟨rfl,(A.swap.duo_old h.feasible I hn H).resolve_right
      (fun hp => hT (released_hit (mem_exteriorBases.mp hp).1))⟩)
  exact False.elim (hT (released_hit (hg I.full)))


theorem duo_released_shared (A : C.ShortDuo (X.entry i) e f g r r)
    (H : C.ExteriorOption g k) :
    X.PartialBill K P D L i (fun _ T => ¬∃ a ∈ releasedEdges C, a ∈ T) (131/2) := by
  obtain ⟨p,E⟩ := A.first.basic.primary
  obtain ⟨q,B⟩ := A.second.basic.primary
  have hh := X.duo_pair_both K P D L (i:=i) ⟨_,_,E.payment h B A.single A.left A.right A.ef⟩
  have ht := X.duo_tail_only h K P D L A.third
  refine X.duo_uncovered K P D L (X.join_bill K P D L ht hh) ?_ (by norm_num)
  intro b σ c T t l I hn hT
  have hm := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hm
  have hk := A.old_ne h H.2
  rcases hm with rfl|rfl|rfl
  · exact .inr (.inl (E.singleton A.count_first ((mem_union.mp
      (A.third_option h H hk I.full)).resolve_right (fun hx => hT (released_hit hx)))))
  · exact .inr (.inr (B.singleton A.swap.count_first ((mem_union.mp
      (A.swap.third_option h H hk I.full)).resolve_right (fun hx => hT (released_hit hx)))))
  cases b
  · exact .inl ⟨rfl,I.demand_mem⟩
  exact False.elim (hT (released_hit (mem_exteriorBases.mp (A.duo_gap h.feasible I hn)).1))

theorem duo_released (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬C.IndependentList (X.entry i)) :
    X.PartialBill K P D L i (fun _ T => ¬∃ a ∈ releasedEdges C, a ∈ T) 80 := by
  by_cases hr : r = s
  case neg => exact X.duo_released_pair h K P D L A (A.third_lists h hr).1
  subst s
  by_cases hg : ∃ k, C.ExteriorOption g k
  · obtain ⟨_,H⟩ := hg
    exact X.duo_uncovered K P D L (X.duo_released_shared h K P D L A H)
      (fun _ _ _ _ _ _ _ _ hh => hh) (by norm_num)
  refine X.duo_released_pair h K P D L A ?_
  by_cases he : ∃ a, C.ExteriorOption e a
  · obtain ⟨_,H⟩ := he
    exact A.gap_has_base h H
  by_cases hf : ∃ a, C.ExteriorOption f a
  · obtain ⟨_,H⟩ := hf
    exact A.swap.gap_has_base h H
  exfalso
  apply hn
  apply IndependentList.common A
  intro p hp a ha
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact he ⟨_,ha⟩
  · exact hf ⟨_,ha⟩
  exact hg ⟨_,ha⟩

end RegularIndex
end
end Tuza.ColorPlan
