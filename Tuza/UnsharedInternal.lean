import Tuza.UnsharedFailure
import Tuza.ContractFee

/-! # When external contacts are protected, only requests between U sites remain -/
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

open Credits (halfPow bit)
variable {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}
    {R : Finset (Edges V)} (Q : X.Orders)

def uSites : Finset (Fin (singleCount F)) :=
  X.claimPending.filter fun i => ∃ f, X.GiantLong i f

def uBoundary := (univ \ X.uSites).image X.entry

def uSilent (_ : JointDraw V) : GroupLaw V := fun _ _ _ _ => False

theorem u_inside : X.uSites ⊆ X.outsiders X.paidSitesAll :=
  (filter_subset _ _).trans (X.claim_pending_sub.trans (X.page_pending_sub.trans X.pending_smaller))

theorem u_near : X.paidSitesAll ⊆ X.uBoundary := by
  intro S hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp (X.all_sub hs)
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,
    fun hh => (mem_filter.mp (X.u_inside hh)).2 hs⟩)

include h

theorem joined_long (H : X.GiantLong j e)
    (J : C.PriorityJoin (X.entry i) (X.entry j) f l k) : l = e := by
  obtain ⟨g,m,r,a,u,p,b,d,t,A,_⟩ := H
  have hb : C.BasicKey l k :=
    ⟨J.outer,f,C.single_nonbase h.feasible J.left J.first,J.flip.contact⟩
  have hl := J.second
  rw [A.face,mem_insert,mem_insert,mem_singleton] at hl
  rcases hl with hl|rfl|rfl
  · exact hl
  · obtain rfl := A.unique _ hb
    obtain rfl := partner_of_same_red J.flip.contact A.triangle
    exact False.elim (A.ordinary.off_single J.left J.first)
  exact False.elim (A.empty _ hb)

theorem u_internal (i : Fin (singleCount F)) (f r t : Sym2 V) :
    X.LocalDuty X.uBoundary uSilent i f r t := by
  constructor
  · intro j _ hj l k W _
    have hj' : j ∈ X.uSites := by_contra fun hh =>
      hj (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,hh⟩))
    obtain ⟨_,e,H⟩ := mem_filter.mp hj'
    exact .inr (.inr (X.giant_receiver h ((X.joined_long h H W).symm ▸ H) k))
  rintro T _ _ _ w ⟨_,_,_,_,_,_,_,hd⟩
  exact hd

include hi

theorem u_internal_floor (H : X.GiantLong i f) :
    3/8 ≤ X.savingLong X.uBoundary uSilent
      (X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible) i f true := by
  obtain ⟨g,m,r,a,j',p,b,d,t,A,J,ho,_⟩ := H
  have hu := X.u_internal h i f r t
  have hn := (X.splits_sub h hi X.uBoundary A J ho hu.1)
  have hc := (card_le_card hn).trans (slotContacts_bound h)
  have hh := (X.savings_bound h X.uBoundary uSilent
    (X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible) i f true)
  refine le_trans ?_ hh
  have hx := X.retained_floor X.uBoundary uSilent
    (X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible)
    (fun w => card_le_card (X.fixed_at_head h _ _ A.first hu w))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (by positivity))
  by_cases he : (C.exteriorBases f).Nonempty
  · have hf : 0 < (C.exteriorOptions f).card := by
      rw [card_exteriorOptions A.single A.first]
      exact card_pos.mpr he
    obtain ⟨q,hq⟩ := card_pos.mp hf
    have ht := hc.trans ((A.slot_count h hi J ho).2.2 ⟨q,mem_exteriorOptions.mp hq⟩).2
    exact le_trans (by decide +kernel : (3:ℚ)/8 ≤ halfPow 1 * (3/4)^1)
      (mul_le_mul (Credits.halfPow_anti (A.long_options h)) (pow_le_pow_of_le_one
        (by norm_num) (by norm_num) ht) (by norm_num) (Credits.halfPow_nonneg _))
  have ht := hc.trans (A.slot_count h hi J ho).1
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  exact le_trans (by decide +kernel : (3:ℚ)/8 ≤ halfPow 0 * (3/4)^3)
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht)
      (Credits.halfPow_nonneg _))

end
end Tuza.ColorPlan.RegularIndex
