import Tuza.UnsharedOffer

/-! # Issuing all regular orders on the long demand at their actual marginals -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {a b m d p : Sym2 V} {j' : PageGroup (Sym2 V)}

def nonregularList (i : Fin (singleCount F)) (f : Sym2 V) :=
  (C.basicTriangles f).filter (fun T => ¬ X.ToRegular i T)

def enabledOrders (i : Fin (singleCount F)) (f : Sym2 V) :=
  (X.outerNeighbors (X.entry i) f).filter (fun z => 0 < P.p z)

include h
theorem long_fulfills (hf : f ∈ X.entry i) (ht : T ∈ C.basicTriangles f) :
    X.fulfills i T (X.headOrders (X.entry i) f
      (X.outerNeighbors (X.entry i) f) h.feasible) true := by
  intro z e l k H w
  have ho : k ∉ extended G F := by
    obtain ⟨_,p,_,q,hq,rfl⟩ := C.mem_basicTriangles.mp ht
    have hm : q ∈ ({e,l,k} : Edges V) := by rw [←H.2]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact False.elim (hq (mem_union_left _ (IsFeasible.single_sub H.1.first H.1.left)))
    · exact False.elim (hq (mem_union_left _ (IsFeasible.single_sub H.1.second H.1.right)))
    exact hq
  have J := H.1.join ho
  have hfl := X.join_right h J hf (by
    rw [← H.2]
    obtain ⟨_,_,_,_,_,rfl⟩ := C.mem_basicTriangles.mp ht
    simp)
  subst l
  have hz : z ∈ X.outerNeighbors (X.entry i) f :=
    mem_filter.mpr ⟨mem_univ _,_,_,J.flip⟩
  rw [headOrders,dite_eq_left ⟨hz,k,H.1.swap⟩]
  exact mem_singleton_self _

theorem enabled_long (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f p b d t) (ho : t ∉ extended G F)
    (hi : C.DistinctInputs) :
    (X.enabledOrders P i f).card ≤ 4 ∧ ((C.exteriorBases f).Nonempty →
      (X.enabledOrders P i f).card ≤ 2) := by
  have hs : (X.enabledOrders P i f).image X.single ⊆
      (X.enabledUnshared P (X.entry i) f r t).image X.single ∪ X.regSlots (X.entry i) f r d t := by
    intro U hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨hz,hp⟩ := mem_filter.mp hz
    obtain ⟨l,q,H⟩ := (mem_filter.mp hz).2
    by_cases hr : q = r ∨ q = t
    · refine mem_union_right _ (mem_inter.mpr ⟨H.slot_site h.feasible
        (mem_union_left _ (mem_filter.mpr ⟨C.mem_basicTriangles.mpr
          ⟨H.contact,l,C.single_nonbase h.feasible H.right H.second,q,H.outer,rfl⟩,?_⟩)),
          mem_image_of_mem _ hz⟩)
      rcases hr with rfl|rfl <;> simp
    push Not at hr
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr
      ⟨mem_univ _,hp,l,q,H.common h.feasible,H.outer,hr⟩))
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [card_image_of_injective _ X.single_inj,card_image_of_injective _ X.single_inj] at hc
  have hl : (X.regSlots (X.entry i) f r d t).card ≤ C.longSlots f r d t :=
    (card_le_card inter_subset_left).trans (slotSites_count h)
  obtain ⟨_,hu,hh⟩ := A.enabled_slots h hi J ho X P
  refine ⟨by omega,fun hE => ?_⟩
  obtain ⟨_,_⟩ := hh hE
  omega

include hi

theorem regular_list (hf : f ∈ X.entry i) :
    X.PartialBill K P D L i (fun b T => headSet (C.basicTriangles f) b T ∧ X.ToRegular i T)
      (4 * (X.enabledOrders P i f).card) := by
  refine ⟨X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible,
    fun _ _ _ _ => ∅,?_,?_⟩
  · simp only [Tuza.Requests.bill,Tuza.Requests.price,card_empty,Nat.cast_zero,
      Fintype.expect_const,mul_zero,add_zero,Rat.cast_zero]
    rw [X.headOrders_total h hi P _ _ _ h.feasible (fun _ hz => X.outerNeighbor_site hz h.feasible)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [show ((X.enabledOrders P i f).card : ℝ) =
      ∑ _ ∈ X.enabledOrders P i f, (1 : ℝ) by simp]
    unfold enabledOrders
    rw [sum_filter]
    refine sum_le_sum fun z _ => ?_
    split
    · exact (P.p_bounds z).2
    exact le_of_not_gt (by assumption)
  rintro w b σ c s T e k I hd hn ha ⟨⟨rfl,ht⟩,hr⟩
  exact ⟨X.long_fulfills h hf ht,fun hu => False.elim (hu hr)⟩

end
end Tuza.ColorPlan.RegularIndex
