import Tuza.ReceiptAfter

/-! # Enlarging the client domain to include Z outside the page residual

A site already priced by the fallback page rule can return a saving
through a joint request. We remove it from that rule's domain when
charging its new account, preserving every other outside price.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)


variable (E : Finset (Edges V))


def pendingOutside19 := X.pending ∩ X.outsiders X.total19
def paidOutside19 := X.zSites19 ∪ X.dSites19 ∪ (X.pendingOutside19.filter fun i => X.entry i ∈ E)

include h hi in
theorem residual_sub19 : X.residual19 ⊆ X.pendingOutside19 :=
  fun _ hi' => mem_inter.mpr ⟨X.page_pending_sub (mem_sdiff.mp hi').1,X.residual_out19 h hi hi'⟩

theorem available19 : X.pendingOutside19 ⊆ X.outsiders X.total19 := inter_subset_right

variable (he : E ⊆ X.pendingOutside19.image X.entry)
include he
theorem wideOutside19 : Disjoint X.total19 E := by
  refine disjoint_left.mpr fun S hs hS => ?_
  obtain ⟨i,hi',rfl⟩ := mem_image.mp (he hS)
  exact (mem_filter.mp (X.available19 hi')).2 hs

theorem wideSub19 : X.totalAfter21 E ⊆ X.further.image X.entry := by
  rw [totalAfter21,union_left_comm]
  exact union_subset (he.trans (image_mono _ ((X.available19).trans
    (filter_subset _ _)))) X.sub19

theorem wideCard19 :
    (X.totalAfter21 E).card = E.card + X.total19.card := by
  rw [totalAfter21,union_left_comm]
  exact card_union_of_disjoint (X.wideOutside19 E he).symm

theorem wide_unselected :
    X.outsiders (X.totalAfter21 E) = X.outsiders X.paidSitesAll \ X.paidOutside19 E := by
  rw [X.otherAfter21,X.otherSites19]
  ext i
  have hh (ht : X.entry i ∈ E) : i ∈ X.pendingOutside19 := by
    obtain ⟨j,hj,hij⟩ := mem_image.mp (he ht)
    rwa [← X.entry.injective hij]
  simp only [paidOutside19,mem_sdiff,mem_union,mem_filter]
  tauto

include h hi in
theorem wide_decrease19 :
    X.balanceGap (X.totalAfter21 E) X.jointPrice + 10 * (X.discounted E).card ≤
    X.balanceGap X.paidSitesAll X.localClaimPrice - (X.localClaimGap - X.openClaimsGap E) := by
  let A := X.paidOutside19 E
  have hA : A ⊆ X.pending := union_subset
    (union_subset X.zSub19 (X.dSub19.trans X.page_pending_sub))
    ((filter_subset _ _).trans inter_subset_left)
  have hs := hA.trans X.pending_smaller
  have hc : X.balanceGap (X.totalAfter21 E) X.jointPrice + 10 * (X.discounted E).card =
      X.balanceGap (X.totalAfter21 E) X.localClaimPrice := by
    have he : 10 * ((X.discounted E).card : ℝ) =
        ∑ i ∈ X.outsiders (X.totalAfter21 E), if i ∈ X.discountSites then (10:ℝ) else 0 := by
      rw [sum_ite_mem,sum_const,nsmul_eq_mul,mul_comm]; rfl
    rw [he,balanceGap,balanceGap,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold jointPrice; ring
  rw [hc,balanceGap,balanceGap,X.wide_unselected E he,sum_sdiff_eq_sub hs]
  refine sub_le_sub_left ?_ _
  have he : X.localClaimGap - X.openClaimsGap E =
      ∑ i ∈ X.localClaimPending ∩ A, (X.poolPrice X.paidSitesAll i - 86) := by
    unfold localClaimGap openClaimsGap openClaims
    rw [← sum_sdiff_eq_sub (sdiff_subset (s := X.localClaimPending) (t := X.allClients E))]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    by_cases hi' : i ∈ X.localClaimPending
    · have hh : i ∈ X.allClients E ↔ i ∈ A := by
        by_cases hc : i ∈ X.zSites19 ∪ X.dSites19
        · exact iff_of_true (mem_union_left _ hc) (mem_union_left _ hc)
        have hr : i ∈ X.residual19 := X.receipt_sub (mem_sdiff.mpr ⟨hi',hc⟩)
        simp only [A,allClients,paidOutside19,mem_union,mem_filter,hr,X.residual_sub19 h hi hr]
      simp only [mem_sdiff,mem_inter,hh,hi']; tauto
    simp [hi']
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := X.localClaimPending ∩ A) inter_subset_right
    (fun i hu _ => sub_nonneg.mpr (X.receipt_selected (hA hu))))
  refine sum_le_sum fun i hi => ?_
  have hu := (mem_inter.mp hi).1
  rw [localClaimPrice,ite_eq_right (mem_filter.mp hu).2,pagePrice,
    ite_eq_right (mem_filter.mp (X.local_claim_pending_sub hu)).2]

include h hi in
theorem wide_shortfall19 :
    X.balanceGap (X.totalAfter21 E) X.jointPrice + 10 * (X.discounted E).card ≤
      X.extraCredit + X.openClaimsGap E := by
  linarith only [X.wide_decrease19 h hi E he,X.local_claim_shortfall h hi]


variable (R' : ∀ i, C.TicketSite (X.entry i))
theorem plug_wide19 (Y : ∀ j : E, C.TicketSite j.val)
    (hY : ∀ i j, ((Y i).request j).role = .late ∧ ((Y i).request j).paired = false)
    (HF : X.Flat (X.outsiders (X.totalAfter21 E)) R') :
    ∃ Q : ∀ i, C.TicketSite (X.entry i),
      X.Flat (X.outsiders X.total19) Q ∧
      (∑ i ∈ X.outsiders X.total19, ((Q i).fee : ℝ)) =
        (∑ i ∈ X.outsiders (X.totalAfter21 E), ((R' i).fee : ℝ)) +
          ((∑ j : E, (Y j).fee : ℚ) : ℝ) ∧
      (∀ b c T, X.claimList (X.outsiders (X.totalAfter21 E)) R' b c T →
        X.claimList (X.outsiders X.total19) Q b c T) ∧
      ∀ b c T (j : E), (Y j).Due T b c → X.claimList (X.outsiders X.total19) Q b c T := by
  let Q (i) := if hx : X.entry i ∈ E then Y ⟨X.entry i,hx⟩ else R' i
  have outside := X.available19
  rw [X.otherAfter21] at HF ⊢
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro i hu
    unfold Q
    by_cases hx : X.entry i ∈ E
    · rw [dite_eq_left hx]
      exact fun j => ⟨by rw [(hY ⟨_,hx⟩ j).1]; decide, (hY ⟨_,hx⟩ j).2⟩
    rw [dite_eq_right hx]
    exact HF i (mem_filter.mpr ⟨hu,hx⟩)
  · have ht := sum_filter_add_sum_filter_not (X.outsiders X.total19)
      (fun i => X.entry i ∈ E) (fun i => ((Q i).fee : ℝ))
    rw [← ht,add_comm,Rat.cast_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl ?_) ?_
    · intro i hu
      simp only [Q,dite_eq_right (mem_filter.mp hu).2]
    refine sum_bij (fun i hi => (⟨X.entry i,(mem_filter.mp hi).2⟩ : E))
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro i _ j _ h
      exact X.entry.injective (congrArg Subtype.val h)
    · rintro ⟨S,hS⟩ _
      obtain ⟨i,hu,rfl⟩ := mem_image.mp (he hS)
      exact ⟨i,mem_filter.mpr ⟨outside hu,hS⟩,rfl⟩
    intro i hu
    simp only [Q,dite_eq_left (mem_filter.mp hu).2]
  · rintro b c T (hh|⟨i,hu,hd⟩)
    · exact .inl hh
    refine .inr ⟨i,(mem_filter.mp hu).1,?_⟩
    simpa only [Q,dite_eq_right (mem_filter.mp hu).2] using hd
  rintro b c T ⟨S,hS⟩ hd
  obtain ⟨i,hu,rfl⟩ := mem_image.mp (he hS)
  refine .inr ⟨i,outside hu,?_⟩
  simpa only [Q,dite_eq_left hS] using hd

end
end Tuza.ColorPlan.RegularIndex


