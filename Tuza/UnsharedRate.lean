import Tuza.UnsharedMatch

/-! # Combined accounting for long splits and enabled regular orders -/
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

variable {a b m d p l : Sym2 V} {j' : PageGroup (Sym2 V)}

def LocalDuty (i : Fin (singleCount F)) (f r t : Sym2 V) :=
  X.LocalSplits D i f r t ∧
    ∀ T ∈ C.basicTriangles f, ¬ C.Dispensable (X.entry i) T →
      ¬ X.ToRegular i T → ∀ w, ¬X.Delegates D (L w) i T

include h hi
theorem enabled_split (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f p b d t) (ho : t ∉ extended G F)
    (H : X.LocalSplits D i f r t) :
    let n := (X.splitsLong D i f).card
    let k := (X.enabledOrders P i f).card
    n ≤ 3 ∧ n + k ≤ 4 ∧ ((C.exteriorBases f).Nonempty → n ≤ 1 ∧ n + k ≤ 2) := by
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
  have hb := X.split_sites h hi D A J ho H
  obtain ⟨hs,hu,hh⟩ := A.enabled_slots h hi J ho X P
  exact ⟨by omega,by omega,fun hE => by obtain ⟨_,_⟩ := hh hE; omega⟩

theorem regular_price (i : Fin (singleCount F)) (f : Sym2 V) :
    X.totalOrders P (X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible)
      ≤ 4 * (X.enabledOrders P i f).card := by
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

omit hi in
theorem fixed_at_head (hf : f ∈ X.entry i) (H : X.LocalDuty D L i f r t)
    (w : JointDraw V) :
    X.fixedLong D L (X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible)
      i f w true ⊆ C.exteriorBases f := by
  intro T ht
  rcases mem_union.mp (X.fixed_reserved D L _ ht) with hw|hw
  · exact hw
  obtain ⟨ht,hd,⟨_,hn⟩|⟨hn,_,hu⟩⟩ := mem_filter.mp hw
  · exact False.elim (hn (X.long_fulfills h hf ht))
  exact False.elim (H.2 _ ht hd hn w hu)

theorem splits_sub (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f p b d t) (ho : t ∉ extended G F)
    (H : X.LocalSplits D i f r t) :
    X.splitsLong D i f ⊆ C.slotContacts (X.entry i) f r d t := by
  intro T ht
  obtain ⟨j,hj,hD,l,k,Y,rfl⟩ := X.split_opponent h D A ht
  obtain ⟨ht,_,_,hd⟩ := mem_filter.mp ht
  rcases H _ hj hD _ _ Y hd with hr|hr|⟨_,_,_,_,B,B',hb⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨ht,by simp [hr]⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨ht,by simp [hr]⟩)
  exact (Y.slot_or_original h hi A J B ho B').resolve_right fun hh => hb hh.1

theorem split_three (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f p b d t) (ho : t ∉ extended G F)
    (H : X.LocalSplits D i f r t) (hn : (X.splitsLong D i f).card = 3) :
    r ≠ t ∧ ∃ q, {f,q,r} ∈ X.splitsLong D i f ∧ {f,q,r} ∈ triangles G := by
  have hs := X.splits_sub h hi D A J ho H
  have hle : (C.slotContacts (X.entry i) f r d t).card ≤ 3 :=
    (slotContacts_bound h).trans (A.slot_count h hi J ho).1
  have he := eq_of_subset_of_card_le hs (by rw [hn];exact hle)
  have h₁ := slotContacts_bound (C := C) (S := X.entry i) (f := f) (r := r) (d := d) (l := t) h
  rw [← he,hn,longSlots] at h₁
  have h₂ := SameShort.count h.feasible (C.calls_free h.feasible J.call)
    (C.sameShorts f r d) (fun _ ht => (mem_sameShorts h.feasible).mp ht)
  have ht : ∃ T ∈ C.sharedBasic f r t, t ∉ T := by
    by_contra! hu
    have h₃ : (C.sharedBasic f r t).card ≤ 1 :=
      one_red A.single A.first ho _ (fun _ hT => ⟨(mem_filter.mp hT).1,hu _ hT⟩)
    omega
  obtain ⟨T,hT,ht⟩ := ht
  have hr := (mem_filter.mp hT).2.resolve_right ht
  obtain ⟨q,rfl,hT',_⟩ := basic_of_outer_mem A.single A.first A.outer (mem_filter.mp hT).1 hr
  exact ⟨ne_of_mem_of_not_mem hr ht,_,he.symm ▸ mem_union_left _ hT,hT'⟩

end
end Tuza.ColorPlan.RegularIndex
