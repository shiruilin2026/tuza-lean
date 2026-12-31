import Tuza.ProviderFund
/-! # Allocation of tail promises and released bases -/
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

variable {d p q l m a : Sym2 V}




variable (E : Edges V) (R : SiteSet F)

def providerCharge (j i : Fin (singleCount F)) :=
  if i = j then X.providerCost E else 0

include h hi

theorem provider_assist (he : E ⊆ C.blue)
    (hj : j ∈ X.outsiders X.paidSitesAll) (hn : i ∉ X.localProviders)
    {z : ℝ} (H : X.Assisted K P X.paidSitesAll L E i z) :
    X.NetClaim K P X.paidSitesAll L (X.giveContract E X.localProviders j) i (z + X.providerCharge E j i) := by
  obtain ⟨Y,hp,hY⟩ := X.provider_supply h hi K E he
  let Z : C.MarkBuy := if i = j then Y else fun _ _ _ => ∅
  have hz : (markBill (C := C) Z : ℝ) ≤ X.providerCharge E j i := by
    by_cases h : i = j
    · simpa only [Z,providerCharge,h,↓reduceIte] using hp
    simp [Z,h,providerCharge,markBill]
  obtain ⟨R',Q,A,hq,hA,hR⟩ := H
  let B (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun b σ c => A w s b σ c ∪ Z b σ c
  refine ⟨R',Q,B,?_,?_,hR⟩
  · have hs (w) : X.ClaimCost P Q B w ≤ X.ClaimCost P Q A w + X.providerCharge E j i := by
      have hu := expect_le_expect (s := univ) fun s _ =>
        MarkBuy.union_bound (C := C) (A w s) (Z)
      rw [expect_add_distrib,Fintype.expect_const] at hu
      have hv := (Rat.cast_le (K := ℝ)).mpr hu
      rw [Rat.cast_add] at hv
      unfold ClaimCost B
      linarith only [hv,hz]
    have ht := expect_le_expect (s := univ) fun w _ => hs w
    conv_rhs at ht => rw [expect_add_distrib,Fintype.expect_const]
    linarith only [ht,hq]
  intro w
  constructor
  · intro b σ c s T hm hx hh
    obtain ⟨hij,ht⟩ := hm.resolve_right (fun h => ‹i ∉ X.localProviders› h.1)
    have h₀ := hh.mono_right subset_union_right
    rw [show Z = Y by simp [Z,hij]] at h₀
    exact hY _ _ _ _ ht hx h₀
  intro b σ c s T e k I hd hs hh
  refine (hA w b σ c s T e k I hd hs (hh.mono_right subset_union_left)).imp_left ?_
  rintro (ht|⟨rfl,a,ha,hg⟩)
  · exact ⟨j,hj,.inl ⟨rfl,.inl ht⟩⟩
  by_cases hx : a ∈ X.localProviders
  · exact ⟨a,(mem_inter.mp hx).2,.inr ⟨hx,rfl,hg⟩⟩
  exact ⟨j,hj,.inl ⟨rfl,.inr ⟨rfl,a,mem_sdiff.mpr ⟨ha,hx⟩,hg⟩⟩⟩

omit h hi in
theorem provider_net (he : releasedEdges C ⊆ E) (H : X.Provide K i)
    (hj : j ∈ X.outsiders X.paidSitesAll) (hij : i ≠ j) :
    X.NetClaim K P X.paidSitesAll L (X.giveContract E R j) i (145/2) := by
  obtain ⟨Y,hq,hY,hS⟩ := H
  let W := TicketSite.nil C (X.entry_single i)
  refine ⟨W,fun _ => X.noRequests,fun _ _ => Y,?_,?_,fun a => False.elim (notMem_empty _ a.property)⟩
  · refine (add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr W.net_le)).trans ?_
    simp only [W,ClaimCost,Fintype.expect_const,X.no_orders,TicketSite.nil_fee,Rat.cast_zero,add_zero,zero_add]
    have hp := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hp
    exact hp
  intro w
  constructor
  · intro b σ c s T hm hs
    obtain ⟨_,rfl,hg⟩ := hm.resolve_left (fun h => hij h.1)
    exact hY σ c T hg hs
  intro b σ c s T e k I hd hs hh
  obtain ⟨a,ha,ht⟩ := hS b σ c T e k I hd hs hh
  exact .inl ⟨j,hj,.inl ⟨rfl,.inl ⟨a,he ha,ht⟩⟩⟩

end
end Tuza.ColorPlan.RegularIndex
