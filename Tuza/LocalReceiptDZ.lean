import Tuza.LocalReceiptClients

/-! # Joint service of selected Z, D′ and outside claimants -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
    {Z D : Finset (Edges V)} (A : ∀ i : Z, C.Z19Site i.val) (B : ∀ i : D, C.D19Site i.val)

include h hi A B in
theorem receipts_DZ [Nonempty V] (L : C.KLabels X.shortMembers)
    (hd : Disjoint Z D) (hout : Disjoint X.paidSitesAll (Z ∪ D))
    (U' : Finset (Fin (singleCount F))) (R' : ∀ i, C.TicketSite (X.entry i))
    (HF : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) :
    X.LocalCarePages P K (X.paidSitesAll ∪ (Z ∪ D)) (X.selectedRule L)
      (X.claimList U' R')
      (X.mainPrice + (82 * Z.card + 151/2 * D.card) + ∑ i ∈ U', ((R' i).fee : ℝ))
      19 (packingNumber G + 2 * (X.paidSitesAll ∪ (Z ∪ D)).card) := by
  let R : (Z × Bool) ⊕ D → C.Short19Request :=
    Sum.elim (fun j => (A j.1).requests h j.2) (fun i => (B i).request)
  let u (i : Z) : C.MarkTally := fun b σ c => ((A i).long b σ c).card
  have hu : C.MarkBound (MarkBuy.pack (fun i => (A i).long)) (fun b σ c => ∑ i, u i b σ c)
      19 Z.card := by
    simpa [u] using MarkBound.pack (fun i => (A i).local_long)
  have hb : C.tallyWeight (fun b σ c => ∑ i, u i b σ c) ≤ 58 * Z.card := by
    rw [C.tally_sum u]
    simp [u,fun i => (A i).long_price h,mul_comm]
  choose Y hl hp ht using (fun i => (B i).payment h K)
  let v (i : D) : C.MarkTally := fun b σ c => (Y i b σ c).card
  have hv : C.MarkBound (MarkBuy.pack Y) (fun b σ c => ∑ i, v i b σ c) 19 D.card := by
    simpa [v] using MarkBound.pack hl
  have hc : C.tallyWeight (fun b σ c => ∑ i, v i b σ c) ≤ 127/2 * D.card := by
    rw [C.tally_sum v]
    simpa [v,mul_comm] using sum_le_sum (s := univ) (fun i _ => hp i)
  have hh := (C.tally_add (fun b σ c => ∑ i, u i b σ c)
    (fun b σ c => ∑ i, v i b σ c)).le.trans (add_le_add hb hc)
  have he : 82 * (Z.card : ℝ) + 151/2 * D.card =
      (58 * Z.card + 127/2 * D.card) + 12 * Fintype.card ((Z × Bool) ⊕ D) := by
    simp; ring
  rw [he]
  refine X.receipt_clients h hi P K U' R' R L HF ho hout (hu.union hv) ?_ hh ?_
  · rw [card_union_of_disjoint hd,Nat.cast_add]
    linarith only [Nat.cast_nonneg (α := ℝ) Z.card, Nat.cast_nonneg (α := ℝ) D.card]
  intro b σ c S hs T e k I _ hn hd
  rcases mem_union.mp hs with hs|hs
  · let i : Z := ⟨S,hs⟩
    have hm : (A i).long b σ c ⊆ MarkBuy.pack (fun i => (A i).long) b σ c :=
      subset_biUnion_of_mem (fun i => (A i).long b σ c) (mem_univ i)
    obtain ⟨j,hj⟩ := (A i).short_only h I hn (hd.mono_right (hm.trans subset_union_left))
    exact ⟨.inl (i,j),hj⟩
  let i : D := ⟨S,hs⟩
  have hm : Y i b σ c ⊆ MarkBuy.pack Y b σ c :=
    subset_biUnion_of_mem (fun i => Y i b σ c) (mem_univ i)
  exact ⟨.inr i,ht i b σ c _ _ _ I hn (hd.mono_right (hm.trans subset_union_right))⟩

include h in
theorem claim_expand {i : Fin (singleCount F)} {p : ℝ} {E : Finset (Edges V)}
    (L : C.KLabels X.shortMembers)
    (H : X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule L) i p) :
    X.LocalMarkClaim P K (X.paidSitesAll ∪ E) (X.selectedRule L) i p := by
  obtain ⟨R,Q,Y,u,hl,hp,ha,hf⟩ := H
  refine ⟨R,Q,Y,u,hl,hp,?_,hf⟩
  intro w b σ c s T e k I hd hn hg
  rcases ha w b σ c s T e k I hd hn hg with H|H|⟨hf,hm⟩
  · exact .inl H
  · exact .inr (.inl H)
  right
  right
  refine ⟨hf,fun hnr => ?_⟩
  obtain ⟨hx,hy⟩ := hm hnr
  refine ⟨hx,?_⟩
  split
  · refine or_iff_not_imp_left.mpr fun hb hr => ?_
    have hr' : X.Delegates X.paidSitesAll (X.selectedRule L w) i T := by
      obtain ⟨U,_,f,e,r,J,he,hU⟩ := hr
      exact ⟨U,mem_union_left _ hU.1,f,e,r,J,he,hU⟩
    rw [ite_eq_left (X.delegate_near h _ _ hr')] at hy
    exact hy.resolve_left hb hr'
  rename_i hn'
  have hm' : ¬ X.Near X.paidSitesAll i T := by
    rintro ⟨j,hj,hU,hT⟩
    exact hn' ⟨j,hj,mem_union_left _ hU,hT⟩
  rwa [ite_eq_right hm'] at hy

end RegularIndex

end
end Tuza.ColorPlan

