import Tuza.Close19Solution

/-! # Every exterior addition can be a full unpaired prime use

The register now covers this contact on both branches. After the
guaranteed reserve, its net charge is 69/4, saving a half unit over
buying a separate tail activation and a light use on heads.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J]
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

theorem TicketSite.prime_receipt19 (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (hl : C.LightEligible S W) :
    ∃ P : C.TicketSite S,
      (∀ j, (P.request j).role ≠ .both ∧ (P.request j).paired = false) ∧
      P.after19 = 69/4 ∧
      ∀ (K : C.BlockKit) b σ c, ¬K.secured b σ c W → P.Due W b c := by
  obtain ⟨N,hn,hr⟩ := (show C.LightContact W from ⟨S,hs,hl⟩).nominate hf
  let M := Nomination.prime N.use (N.free (by simp [hr,TicketRole.conditional]))
  have he : M.contact = W := hn
  have hp : M.demand ∈ S := by
    obtain ⟨e,he',ht,_⟩ := hl
    obtain ⟨_,_,_,_,_,_,heq⟩ := C.mem_baseTriangles.mp (mem_exteriorBases.mp ht).1
    rwa [← M.own_demand hf hs he' (by rw [he,heq];simp)]
  let P : C.TicketSite S := ⟨hs,{W},fun _ => M,
    fun i => he.trans (mem_singleton.mp i.property).symm,fun _ => hp,
    fun _ _ h => False.elim (by cases h)⟩
  refine ⟨P,fun j => ⟨by change TicketRole.prime ≠ .both;decide,rfl⟩,?_,?_⟩
  · norm_num [TicketSite.after19,TicketSite.fee,P,M,Nomination.prime,TicketRole.reserved19,
      TicketRole.rate]
  intro K b σ c hu
  let i : P.contacts := ⟨W,mem_singleton_self _⟩
  exact ⟨i,he.symm,M.activated hf (by rw [he];exact hu : ¬ K.secured b σ c M.contact),trivial⟩

include h in
theorem PrimeRule.billed19 (A : C.PrimeRule S T W e f r) :
    LatePair.BilledSolo19 C S {T} (C.exteriorPrice19 e - 1/2) 1 := by
  obtain ⟨Z,hZ,hz,hc⟩ := prime_purchase7 (C := C) h.feasible A.single A.long (Subset.refl _)
  obtain ⟨R,hR,hfee,hDue⟩ := TicketSite.prime_receipt19 h.feasible A.single A.light
  refine ⟨R,fun _ _ => Z,_,hR,MarkBound.exact_size
    (fun _ => (hZ.map Finset.card).mono (by decide)),?_,?_⟩
  · rw [C.tally_exact,hfee,exteriorPrice19]
    have hz' : markBill (C := C) (fun _ _ => Z) ≤ 116 * rate (C.fullTriangles e).card := by
      simp only [markBill,Fintype.expect_const]
      linarith only [hz]
    have hw := (Rat.cast_le (K := ℝ)).mpr hz'
    push_cast at hw ⊢
    linarith only [hw]
  intro K b σ c V' g k I hu hd
  rcases A.complete I with rfl|rfl|rfl
  · exact False.elim (hc K b σ c _ I.full hu hd)
  · exact .inr (mem_singleton_self _)
  exact .inl (hDue K b σ c hu)

end
end Tuza.ColorPlan

