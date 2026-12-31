import Tuza.Draft19Final
import Tuza.Close19Support
import Tuza.Sub18Geometry

/-! ## Identifying the two actual users in the restricted D′ rule

The exceptional tariff forces a unique additional light use on this
base, and the common point of the D′ contacts forces the mixed geometry.
The choice of the tip is made before any vertex bits are drawn. -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {B : Batch C J} {h : IsOptimal (triangles G) F}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    {T S : Edges V} {p q r : Sym2 V}

theorem not_paired_join (B : Batch C J) (h : IsOptimal (triangles G) F)
    (ho : ∀ j, B.single j ≠ T) (H : C.PriorityJoin S T p q r) :
    ({p,q,r} : Edges V) ∉ B.pairs := by
  intro hm
  obtain ⟨i,j,hn,hi,hj⟩ := (mem_filter.mp hm).2
  have eq (k : J) (hk : B.request k = {p,q,r}) : B.short k = p := by
    have ht := B.contains k
    rw [hk,mem_insert,mem_insert,mem_singleton] at ht
    have he : B.short k ∈ B.single k := (B.row k).second
    refine ht.resolve_right ?_
    rintro (hh|hh)
    · exact ho k (singleton_injective (h.feasible.owner (B.row k).single H.right
        (show B.short k ∈ support {B.single k} by simpa using he)
        (by rw [hh];simpa using H.second)))
    exact H.outer (mem_union_left _ (IsFeasible.single_sub (B.row k).single (hh ▸ he)))
  exact hn (B.short_inj h ((eq i hi).trans (eq j hj).symm))

namespace Setup
variable (R : B.Setup h P) {j : J} {Z : C.Short19Request}

structure Exception (R : B.Setup h P) (j : J) (Z : C.Short19Request) where
  outer : j ∈ B.exposed
  site : E
  slot : (P site).contacts
  light : ((P site).request slot).role = .light
  same : ((P site).request slot).book = (R.A.row (.inl ⟨j,outer⟩)).book
  pair : RestrictedPair (R.A.row (.inl ⟨j,outer⟩)) ((P site).request slot) Z

theorem exceptional (hpay : R.tariff j = 43/4)
    (hs : Z.source = B.single j) (ht : Z.contact = B.request j) :
    Nonempty (R.Exception j Z) := by
  have he : j ∈ B.exposed := by
    by_contra ha
    rw [tariff,dite_eq_right ha] at hpay
    norm_num at hpay
  let i : B.exposed := ⟨j,he⟩
  have hr : R.A.restricted18 (R.A.row (.inl i)).book := by
    by_contra ha
    rw [tariff,dite_eq_left he,TicketSheet.tariff18,ite_eq_right ha] at hpay
    norm_num at hpay
  have hp : (R.A.row (.inl i)).role = .prime := by
    rw [R.first,(B.use_spec h i).2.2.1]
  obtain ⟨k,hk,hl,hb,_⟩ := R.A.sole_light h _ hp hr.2.2.2.2
  have hm : ∃ y, C.ShortMixed (R.A.row (.inl i)).b (R.A.row (.inl i)).x
      (R.A.row (.inl i)).a y Z.demand Z.other Z.red := by
    obtain ⟨_,u,hu,hw⟩ := B.registered j (mem_filter.mp he).2
    have ha := B.use_spec h i
    apply Nomination.mixed (q := u) h.feasible (Z.joined.common h.feasible).ne
    · rw [R.first,hs]; exact ha.2.1
    · rw [ht]; exact hu
    rw [R.first,ha.1]; exact hw
  have H := R.A.twin (Z := Z) h _ _ hk hb hm
  rcases k with k|⟨m,n⟩
  · rw [R.first,(B.use_spec h k).2.2.1] at hl
    contradiction
  rw [R.other] at hl hb H
  exact ⟨⟨he,m,n,hl,hb,Classical.choice H⟩⟩

end Setup
end
end Tuza.ColorPlan.Draft19.Batch
