import Tuza.UnsharedGiverKeys

/-! # Covering all the obligations of a short giver after buying the released edges -/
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


open scoped Classical

namespace Giver
open BlockKit.OfferedPart

variable (K : C.BlockKit)

theorem head_offer (hb : e ∈ C.blue) (hc : (C.basicTriangles e).card ≤ 1) :
    K.OfferedPart (fun b T => b = true ∧ T ∈ C.basicTriangles e) (head C e) 4 := by
  by_cases hh : C.basicTriangles e = ∅
  · refine ⟨fun _ _ _ => ∅,by simp [markBill,head,hh],fun _ => .const _,?_⟩
    intro _ _ _ _ _ _ h
    exact notMem_empty _ (hh ▸ h.2)
  obtain ⟨T,ht⟩ := nonempty_iff_ne_empty.mpr hh
  obtain ⟨ht',a,ha,r,_,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨Y,hy,hl,hY⟩ := heads (K := K) ht' hb (C.nonbase_blue ha)
  refine ⟨Y,by rwa [head,ite_eq_right hh],hl,?_⟩
  intro b σ c U hn hd hU
  exact hY b σ c U hn hd ⟨hU.1,card_le_one.mp hc _ hU.2 _ ht⟩

theorem tail_offer (hb : e ∈ C.blue) (he : e ∈ G.edgeSet) (hc : (C.basicTriangles e).card ≤ 1) :
    K.OfferedPart (fun b T => b = false ∧ e ∈ T ∧ (Clean C e → T ∈ C.basicTriangles e))
      (tail C e) 0 := by
  by_cases hcl : Clean C e
  case neg =>
    obtain ⟨Y,hy,hl,hY⟩ := blue_tail (K := K) hb he
    refine ⟨Y,by rwa [tail,ite_eq_right hcl],hl,?_⟩
    intro b σ c U hn hd hU
    exact hY b σ c U hn hd ⟨hU.1,hU.2.1⟩
  by_cases hh : C.basicTriangles e = ∅
  · refine ⟨fun _ _ _ => ∅,by simp [markBill,tail,hcl,hh],fun _ => .const _,?_⟩
    intro _ _ _ _ _ _ h
    exact notMem_empty _ (hh ▸ h.2.2 hcl)
  obtain ⟨T,ht⟩ := nonempty_iff_ne_empty.mpr hh
  obtain ⟨ht',a,ha,r,_,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨Y,hy,hl,hY⟩ := tails (K := K) ht' hb (C.nonbase_blue ha)
  refine ⟨Y,by rwa [tail,ite_eq_left hcl,ite_eq_right hh],hl,?_⟩
  intro b σ c U hn hd hU
  exact hY b σ c U hn hd ⟨hU.1,card_le_one.mp hc _ (hU.2.2 hcl) _ ht⟩

end Giver

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit)

include h hi

theorem give_short (hu : i ∈ X.givers)
    (hshort : ∀ e ∈ X.entry i, (C.basicTriangles e).card ≤ 1) :
    ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ 69 ∧
      (∀ σ c T, X.Gives i T → ¬K.secured false σ c T → ¬Disjoint T (Y false σ c)) ∧
      (∀ b σ c T e k, C.Incidence (X.entry i) T e k → ¬C.Dispensable (X.entry i) T →
        ¬K.secured b σ c T → Disjoint T (Y b σ c) → ∃ a ∈ releasedEdges C, a ∈ T) := by
  obtain ⟨_,_,T,e,k,I,hk,hd⟩ := mem_filter.mp hu
  have hs := X.entry_single i
  have he := I.2.2.1
  have h₀ := I.basic hk
  obtain ⟨ht,p,hp,r,hr,rfl⟩ := C.mem_basicTriangles.mp h₀
  have hc := triangles_triple G _ ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  obtain ⟨f,hf',g,hg',hfg⟩ := one_lt_card.mp (show 1 < ((X.entry i).erase e).card by
    rw [card_erase_of_mem he,hc]; omega)
  obtain ⟨hfe,hf⟩ := mem_erase.mp hf'
  obtain ⟨hge,hg⟩ := mem_erase.mp hg'
  have hef := hfe.symm
  have heg := hge.symm
  have hsite : X.entry i = {e,f,g} := (eq_of_subset_of_card_le
    (insert_subset he (insert_subset hf (singleton_subset_iff.mpr hg)))
    (by rw [hc,card_insert_of_notMem (by simp [hef,heg]),card_pair hfg])).symm
  obtain ⟨a,b,H,J,hra,hrb,hab⟩ :=
    Giver.off_classes h hi hs he hf hg hef heg hfg ht hr hd
  have hcost := Giver.short_price h hs he hf hg hef heg hfg
    (show C.BasicKey e r from ⟨hr,_,hp,ht⟩) H J hra hrb hab
  have tail (x) (hx : x ∈ X.entry i) := Giver.tail_offer K (C.single_edge_blue h.feasible hs hx)
    (h.feasible.occupied_edges (IsFeasible.single_sub hs hx)) (hshort x hx)
  have head (x) (hx : x ∈ X.entry i) := Giver.head_offer K (C.single_edge_blue h.feasible hs hx)
    (hshort x hx)
  obtain ⟨Y,hy,_,hY⟩ := ((tail e he).pair ((tail f hf).pair (head f hf))).pair
    ((tail g hg).pair (head g hg))
  refine ⟨Y,hy.trans hcost,?_,?_⟩
  · rintro σ c U ⟨u,l,J,hl,hd'⟩ hn ha
    obtain rfl := dispense_unique h hi hs I hd J hd'
    exact hY false σ c U hn ha (.inl (.inl ⟨rfl,J.demand_mem,fun _ => J.basic hl⟩))
  intro b σ c U u l W hnd hn ha
  by_cases hb : U ∈ C.baseTriangles u
  · exact released_hit hb
  have hw := W.2.2.1
  rw [hsite,mem_insert,mem_insert,mem_singleton] at hw
  exfalso
  apply hY b σ c U hn ha
  cases b
  · have hclean : Giver.Clean C u → U ∈ C.basicTriangles u :=
      fun hc => (mem_union.mp (only_exterior_plain hc W.full)).resolve_right hb
    rcases hw with rfl|rfl|rfl
    · exact .inl (.inl ⟨rfl,W.demand_mem,hclean⟩)
    · exact .inl (.inr (.inl ⟨rfl,W.demand_mem,hclean⟩))
    exact .inr (.inl ⟨rfl,W.demand_mem,hclean⟩)
  have hb' := W.basic ((W.at_outer h.feasible hn).1.resolve_right
    (fun H => hb (mem_exteriorBases.mp (W.option H)).1))
  rcases hw with rfl|rfl|rfl
  · exact False.elim (hnd ((card_le_one.mp (hshort _ he) _ h₀ _ hb') ▸ hd))
  · exact .inl (.inr (.inr ⟨rfl,hb'⟩))
  exact .inr (.inr ⟨rfl,hb'⟩)

end RegularIndex
end
end Tuza.ColorPlan
