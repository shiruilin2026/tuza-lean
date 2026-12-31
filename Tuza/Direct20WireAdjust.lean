import Tuza.Direct20WireFunded

/-! ## §17. The allowance for individual designations

When one designated contact itself is dispensable, its partner cannot
also be dispensable. Hence n+1 requests cost at most 9+10.75n. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}



open scoped Classical

include h in
theorem Primary.partner_incidence (A : C.Primary e f r)
    (hs : {S} ∈ F) (he : e ∈ S) (hp : SinglePartner F S {e,f,r}) :
    C.Incidence S {e,f,r} e r := by
  obtain ⟨R,hr,hn,hm⟩ := hp
  obtain ⟨a,ha,hR⟩ := not_disjoint_iff.mp hm
  have hf : f ∈ R := by
    rw [mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact False.elim (hn (singleton_injective (h.feasible.owner hr hs
        (by simpa using hR) (by simpa using he))))
    · exact hR
    exact False.elim (A.outer (mem_union_left _ (IsFeasible.single_sub hr hR)))
  exact (show C.PriorityJoin S R e f r from
    ⟨hs,hr,he,hf,A.outer,A.triangle⟩).incidence h.feasible

namespace DraftRow

include h hi in
theorem one_required {n : ℕ} (hn : U.card ≤ n + 1)
    (ht : T ∈ U) (hd : C.Dispensable S T) :
    (∑ R ∈ U, (C.recipientOffer S R .standard).price) ≤ 9 + n * (43/4) := by
  have hl : (U.erase T).card ≤ n := by rw [card_erase_of_mem ht]; omega
  rw [←add_sum_erase _ _ ht,recipientOffer.local_disp h hi hd]
  apply add_le_add (by decide +kernel)
  refine le_trans (sum_le_sum (fun R _ => recipientOffer.max_price C S R)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by norm_num)

theorem realize {q : ℚ} (hc : U.card ≤ 3)
    (H : ∀ T ∈ U, C.DraftDuty S T o)
    (P : K.DraftPlan S (fun b T => b = true ∧ T ∈ U) q)
    (hp : (∑ T ∈ U, (C.recipientOffer S T o).price) ≤ q) :
    ∃ A : DraftRow K S, A.Funded ∧ (∑ T ∈ A.requests, (A.offerAt T).price) ≤ q := by
  obtain ⟨R,Y,hr,hl,hy,hd⟩ := P
  have hn : (U.card : ℚ) * o.price ≤ q := by
    have hh : (∑ _ ∈ U, o.price) ≤ ∑ T ∈ U, (C.recipientOffer S T o).price := by
      refine sum_le_sum fun T _ => ?_
      unfold recipientOffer
      split
      · rename_i ha
        rw [ha.1]; decide +kernel
      exact le_rfl
    simpa using hh.trans hp
  exact ⟨⟨o,U,hc,H,R,hr,Y,hl,le_trans (add_le_add le_rfl hn) hy,hd⟩,
    le_trans (add_le_add le_rfl hp) hy,hp⟩

theorem relaxed (hc : U.card ≤ 3)
    (H : ∀ T ∈ U, C.DraftDuty S T .relaxed)
    (P : K.DraftPlan S (fun b T => b = true ∧ T ∈ U) 36) :
    ∃ A : DraftRow K S, A.Funded ∧ (∑ T ∈ A.requests, (A.offerAt T).price) ≤ 36 := by
  apply realize hc H P
  have hm : (U.card : ℚ) ≤ 3 := by exact_mod_cast hc
  simp only [recipientOffer,reduceCtorEq,false_and,↓reduceIte,sum_const,nsmul_eq_mul]
  rw [show Offer.relaxed.price = 12 by decide +kernel]
  linarith

end DraftRow

end
end Tuza.ColorPlan
