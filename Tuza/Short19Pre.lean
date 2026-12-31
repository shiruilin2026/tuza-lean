import Tuza.Short19Residual

/-! # Prepaying K and the §20 sites in one priority comparison

A prepayment removes the site from the K omission lottery before
computing any of the transfers from the scarce sites.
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

namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
    {D : Finset (Edges V)} (L : C.KLabels D) (M : ShortGrouping D L.red L.spoke)
    (Y : C.ScarceTable) (A : J → C.Short19Request)
    {π : Order V} (pre : Finset (Edges V))
    {i : Fin (singleCount F)} {g : Sym2 V}

open Credits.Priority (key)

include h in
theorem M_bid_pre19 (J : C.PriorityJoin S (X.entry i) e f r) (H : C.ExteriorOption g r)
    (hi' : i ∈ X.outsideSites) (hout : X.entry i ∉ D) :
    f ∈ L.bids M pre X P S e g := by
  refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,_,J,H⟩,?_⟩)
  intro hp
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨z,_,hz⟩ := (mem_filter.mp hp).2
    exact (mem_sdiff.mp hi').2 ((X.away h hz J.second) ▸ z.property)
  obtain ⟨W,hw,rfl⟩ := mem_image.mp (mem_inter.mp hp).1
  obtain ⟨_,_,B⟩ := L.valid W (L.ask_sub M pre hw)
  have he : X.entry i = W := singleton_injective (h.feasible.owner J.right B.single
    (show L.long W ∈ support {X.entry i} by simpa using J.second) (by simpa using B.first))
  exact hout (he.symm ▸ L.ask_sub M pre hw)

include h hi in

theorem M_wins_pre19 (J : C.PriorityJoin S (X.entry i) e f r)
    (A : C.AtM (X.entry i) f)
    (H : C.Stalled S e g (L.bids M pre X P S e g) π {e,f,r} r)
    (hi' : i ∈ X.outsideSites) (hout : X.entry i ∉ D) :
    ¬ key π f < key π e := by
  obtain ⟨_,_,_,_,B⟩ := A
  rcases H with H|⟨t,H,_⟩|⟨U,hU⟩
  · exact False.elim (J.M_no_P h hi B H)
  · exact False.elim (J.M_no_L h hi B H)
  obtain ⟨hopt,hn⟩ := J.M_shared h hi B U.empty U.edge U.other U.two
  have hc : (C.exteriorOptions g).card ≤ 2 := by
    rw [card_exteriorOptions J.left U.edge,← hn]
    exact card_le_card fun _ he => (mem_exteriorBases.mp he).1
  intro hp
  exact (hU.resolve_left (by omega))
    ⟨_,mem_filter.mpr ⟨X.M_bid_pre19 h P L M pre J hopt hi' hout,hp⟩,by simp⟩



include h hi

theorem order_pre19 (a : C.scarceSites)
    (W : C.PriorityJoin a.val T (Y.first a) f r)
    (hd : ¬C.Dispensable a.val {Y.first a,f,r}) (hk : r ∉ Y.inbox19 A a)
    (hn : ¬Y.obligation L M pre X P (Y.inbox19 A) a π {Y.first a,f,r} r) :
    X.priorityRule D π a.val (Y.first a) f r := by
  refine ⟨a.property,Y.omitted_priority h a W (fun h => hk (mem_union_left _ h)),?_⟩
  intro i hi' hout hf H
  have he : T = X.entry i := singleton_injective (h.feasible.owner W.right (X.entry_single i)
    (show f ∈ support {T} by simpa using W.second) (by simpa using hf))
  subst T
  have hA := ((Y.row a).stalled h hi (Y.face a) W (Y.inbox19 A a) _ π hn).resolve_left hd
  exact X.M_wins_pre19 h hi P L M pre W H hA.2 hi' hout

theorem install_pre19 (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) (hY : Y.normalized) :
    ∃ B : Order V → C.MarkBuy,
      (∀ π, C.MarkBound (B π) (fun b σ c => (B π b σ c).card) 19 (packingNumber G)) ∧
      (𝔼 π, (markBill (C := C) (B π) : ℝ)) +
        X.totalOrders P (Y.orders X (Y.inbox19 A) h.feasible) +
        (∑ T ∈ D, L.budget (Y.enlarged L M pre (Y.inbox19 A)) T) ≤
          86 * C.scarceSites.card + 14 * C.release.card + (∑ T ∈ D, L.budget pre T) + ∑ j, Y.debit19 A j ∧
      (∀ π b σ c j, ¬K.secured b σ c (A j).contact →
        ¬Disjoint (A j).contact (B π b σ c)) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured true σ c W →
        Disjoint W (B π true σ c) →
        ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin a.val T e p k ∧ W = {e,p,k} ∧
          X.priorityRule D π a.val e p k ∧ ¬ C.Dispensable T W ∧
          (∀ z, T = X.single z → ∀ w, e ∈ (Y.orders X (Y.inbox19 A) h.feasible w z p).active true) ∧
          ∀ ρ, ¬ L.referral M (Y.enlarged L M pre (Y.inbox19 A)) ρ true T W p) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        (¬C.Dispensable a.val W ∨ C.BasicKey e k) →
        ¬ K.secured false σ c W → ¬ Disjoint W (B π false σ c)) := by
  let Q := Y.inbox19 A
  obtain ⟨B,hB⟩ := Y.external_tail h hi L M pre X P Q K hd hY (Y.valid19 A h.feasible)
  let E := B.batch
  obtain ⟨R,hL,hcost⟩ := E.stand_alone h
  let H (π : Order V) (c : V → Bool) := E.heads π c ∪ R.edges true c
  have hc (a : C.scarceSites) (π σ c W e k) (I : C.Incidence a.val W e k)
      (hd' : e = Y.first a → C.BasicKey e k → Y.obligation L M pre X P Q a π W k)
      (hn : ¬K.secured true σ c W) : ¬Disjoint W (H π c) :=
    E.head_hit π c σ R hL h.feasible a I hd' hn
  have ht (a : C.scarceSites) (σ c W e k) (I : C.Incidence a.val W e k)
      (hu : ¬C.Dispensable a.val W ∨ C.BasicKey e k)
      (hn : ¬K.secured false σ c W) : ¬Disjoint W (E.tails c σ) := by
    rcases hu with hu|hu
    · exact E.tail_hit c σ a I hu hn
    intro ha
    exact hB a c σ W e k I hu hn (ha.mono_right
      (subset_biUnion_of_mem (fun i => (B.rule i).tails c σ) (mem_univ a)))
  refine ⟨byOrder H E.tails, fun π => ⟨fun _ _ _ => le_rfl,fun _ => E.heads_with_register h R π⟩,
    ?_,?_,?_,fun _ σ c a => ht a σ c⟩
  · have hp := B.paid
    have hw : (72 * (𝔼 π, 𝔼 c, ((H π c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ,
        ((E.tails c σ).card : ℚ))) ≤ E.outlay + R.outlay := by
      simp only [H,WeakBatch.outlay,Register.outlay,E.union_card h R,Nat.cast_add,
        expect_add_distrib,Fintype.expect_const]
      have hn : 0 ≤ (𝔼 c, ((R.edges false c).card : ℚ)) := expect_nonneg fun _ _ => by positivity
      linarith only [hn]
    have hz := (Rat.cast_le (K := ℝ)).mpr (hw.trans hcost)
    change ((_ : ℚ) : ℝ) ≤ ((∑ i, B.price i) + 14 * (C.release.card : ℚ) : ℚ) at hz
    rw [avg_order]
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_sum] at hz ⊢
    dsimp only [Q] at hp
    linarith only [hp,hz,Y.revenue19 A]
  · intro π b σ c j hn
    have I := (A j).opposite h.feasible
    cases b
    · exact ht (A j).dest σ c _ _ _ I (.inr ((A j).basic h.feasible)) hn
    exact hc (A j).dest π σ c _ _ _ I
      (fun _ _ => ScarceRate.receives _ _ _ _ _ _ _ _ (Y.listed19 A j)) hn
  intro π σ c a W e k I hnd hn ha
  obtain ⟨rfl,hk,U,p,hu,Z,rfl,hU,ho⟩ :=
    Y.head_boundary h hi L M pre X P Q (π := π) (fun j => hc j π σ c) a I hn ha
  refine ⟨U,p,hu,Z,rfl,X.order_pre19 h hi P L M Y A pre a Z hnd hk ho,hU,?_,
    fun ρ => Y.no_referral h hi L M pre X P Q a ρ Z ho⟩
  rintro z rfl w
  exact Y.order_regular h hi L M pre X P Q a Z ho w

end RegularIndex

end
end Tuza.ColorPlan

