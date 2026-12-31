import Tuza.UnsharedMatching

/-! # Counting unpaid splits, actual referrals and regular orders together -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
open Credits (bit halfPow)
open Credits.Priority (key wins_pair)
variable (L : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers L.red L.spoke)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}

def uList (i : Fin (singleCount F)) (f : Sym2 V) :=
  X.splitsLong X.paidSitesAll i f ∪ X.uBills L M i f

variable (A : C.Giant (X.entry i) f g m a r j')
include h

theorem u_disjoint (i : Fin (singleCount F)) (f : Sym2 V) :
    Disjoint (X.splitsLong X.paidSitesAll i f) (X.uBills L M i f) := by
  refine disjoint_left.mpr ?_
  intro T ht hu
  obtain ⟨_,_,_,w,H⟩ := mem_filter.mp hu
  exact (mem_filter.mp ht).2.2.1 (X.delegate_near h _ _ H)

include A

theorem u_join (ht : T ∈ X.uList L M i f) :
    ∃ j ∈ X.outsideSites, ∃ l k, C.PriorityJoin (X.entry i) (X.entry j) f l k ∧ T = {f,l,k} := by
  rcases mem_union.mp ht with ht|ht
  · obtain ⟨j,hj,_,hm⟩ := X.split_opponent h _ A ht
    exact ⟨j,hj,hm⟩
  obtain ⟨j,hj,_,hm⟩ := X.u_bill_join h L M A ht
  exact ⟨j,hj,hm⟩

theorem u_sites (t d : Sym2 V) :
    (X.uList L M i f ∩ C.slotContacts (X.entry i) f r d t).card +
      (X.regSlots (X.entry i) f r d t).card ≤ C.longSlots f r d t := by
  let S := X.uList L M i f ∩ C.slotContacts (X.entry i) f r d t
  let R := X.regSlots (X.entry i) f r d t
  let Z := C.slotSites (X.entry i) f r d t
  have aux (T) (hT : T ∈ S) := X.u_join h L M A (mem_inter.mp hT).1
  choose j hj l k W he using aux
  let w := fun T => if ht : T ∈ S then X.entry (j T ht) else ∅
  have hw : S.card ≤ (Z \ R).card := by
    refine card_le_card_of_injOn w ?_ ?_
    · intro T ht
      change T ∈ S at ht
      change w T ∈ Z \ R
      rw [show w T = X.entry (j T ht) from dite_eq_left ht]
      have Y := W T ht
      refine mem_sdiff.mpr ⟨Y.slot_site h.feasible (he T ht ▸ (mem_inter.mp ht).2),?_⟩
      intro hu
      obtain ⟨z,_,hz⟩ := mem_image.mp (mem_inter.mp hu).2
      exact (mem_sdiff.mp (hj T ht)).2 ((X.entry.injective hz : z.val = j T ht) ▸ z.property)
    intro T ht U hu htu
    change T ∈ S at ht
    change U ∈ S at hu
    simp only [w,dite_eq_left ht,dite_eq_left hu] at htu
    have Y := W T ht
    rw [htu] at Y
    obtain ⟨hl,hk⟩ := Y.fixed_contact h (W U hu)
    rw [he T ht,he U hu,hl,hk]
  have hh := Nat.add_le_add_right hw R.card
  rw [card_sdiff_add_card_eq_card (show R ⊆ Z from inter_subset_left)] at hh
  exact hh.trans (slotSites_count h)

include hi

theorem u_count (J : C.SideBase (X.entry i) f p b d t) (ho : t ∉ extended G F) (P : X.Plans) :
    let n := (X.splitsLong X.paidSitesAll i f).card
    let u := (X.uBills L M i f).card
    let x := (X.uList L M i f \ C.slotContacts (X.entry i) f r d t).card
    let k := (X.enabledOrders P i f).card
    n + u ≤ 3 + x ∧ n + u + k ≤ 4 + x ∧
      ((C.exteriorBases f).Nonempty → n + u ≤ 1 + x ∧ n + u + k ≤ 2 + x) := by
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
  have hb := X.u_sites h L M A t d
  have hx := card_inter_add_card_sdiff (X.uList L M i f) (C.slotContacts (X.entry i) f r d t)
  have he : (X.uList L M i f).card = (X.splitsLong X.paidSitesAll i f).card +
      (X.uBills L M i f).card := card_union_of_disjoint (X.u_disjoint h L M i f)
  obtain ⟨hs,hu,hh⟩ := A.enabled_slots h hi J ho X P
  exact ⟨by omega,by omega,fun hE => by obtain ⟨_,_⟩ := hh hE; omega⟩

end
end Tuza.ColorPlan.RegularIndex
