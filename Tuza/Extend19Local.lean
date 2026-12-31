import Tuza.Extend19Account

/-! # The exterior base is paid by one light receipt and a tail activation -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests
open scoped Classical
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}

open Credits (halfPow)


theorem prime_purchase7 (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F) (he : e ∈ S)
    (hu : U ⊆ C.fullTriangles e) :
    ∃ Z : (V → Bool) → Edges V, Cut.Reads 7 Z ∧
      (𝔼 c, ((Z c).card : ℚ)) ≤ rate U.card ∧
      ∀ (K : C.BlockKit) coin σ c T, T ∈ U → ¬K.secured coin σ c T → ¬Disjoint T (Z c) := by
  have hb (T : U) : ∃ p ∈ T.val, C.Trial e p := by
    obtain ⟨T, ht⟩ := T
    obtain ⟨ht, p, hp, r, hr, rfl⟩ := C.mem_fullTriangles.mp (hu ht)
    exact ⟨p, by simp, hp, r, hr, ht⟩
  choose p hm hp using hb
  let A := univ.image p
  have D : C.Tests e A := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact hp x
  have hA : A.card ≤ U.card := card_image_le.trans (by simp)
  refine ⟨onDemand e A, D.demand_local.mono (by decide), ?_, ?_⟩
  · exact (onDemand_mean D hf (hf.occupied_edges (IsFeasible.single_sub hs he))).trans
        (duo_rate hA)
  intro K coin σ c T ht hn
  have ht' : e ∈ T := by
    obtain ⟨_, _, _, _, _, rfl⟩ := C.mem_fullTriangles.mp (hu ht)
    simp
  have he' : Cut.same c e = false := Bool.eq_false_iff.mpr
    (fun hh => hn ⟨e, ht', .inl ⟨C.single_edge_blue hf hs he, hh⟩⟩)
  have hx : ¬Pass e A c := fun H => hn ⟨_, hm ⟨T, ht⟩, .inl
    ⟨(hp ⟨T, ht⟩).blue, H.2 _ (mem_image_of_mem _ (mem_univ _))⟩⟩
  exact not_disjoint_iff.mpr ⟨e, ht', by simp [onDemand, he', hx]⟩



def exteriorPrice19 (C : ColorPlan G F) (e : Sym2 V) : ℝ :=
  ((116 * rate (C.fullTriangles e).card + 71/4 : ℚ) : ℝ)

include h in
theorem PrimeRule.solo19 (A : C.PrimeRule S T W e f r) :
    LatePair.OpenSolo19 C S {T} (C.exteriorPrice19 e) 1 := by
  obtain ⟨Z,hZ,hz,hc⟩ := prime_purchase7 (C := C) h.feasible A.single A.long (Subset.refl _)
  obtain ⟨R,_,hR,hfee,hDue⟩ := TicketSite.light_receipt h.feasible A.single (U := {W})
    (fun _ ht => (mem_singleton.mp ht).symm ▸ A.light)
  have hf : R.fee = 27/4 := by simpa using hfee
  obtain ⟨M,N,H⟩ := A.payment
  let Q (c : V → Bool) := if N c then ({r} : Edges V) else ∅
  let Y : C.MarkBuy := fun b _ c => if b then ∅ else Q c
  refine ⟨R,fun b σ c => Z c ∪ Y b σ c,_,hR.safe,MarkBound.exact_size ?_,?_,?_⟩
  · intro σ
    simpa [Y] using (hZ.map Finset.card).mono (by decide : 7 ≤ 8)
  · rw [C.tally_exact,←Rat.cast_add,exteriorPrice19]
    apply Rat.cast_le.mpr
    have hy : markBill (C:=C) Y = 11 := by
      have hm : (𝔼 c, ((Q c).card : ℚ)) = 1/4 := by
        rw [← H.rates.second]
        refine expect_congr rfl fun c _ => ?_
        by_cases he : N c <;> simp [Q,he,Credits.bit]
      norm_num [markBill,Y,hm]
    have hb := MarkBuy.union_bound (C:=C) (fun _ _ => Z) Y
    rw [hy] at hb
    have hz' : markBill (C:=C) (fun _ _ => Z) ≤ 116 * rate (C.fullTriangles e).card := by
      simp only [markBill,Fintype.expect_const]
      linarith only [hz]
    exact (add_le_add_left hb _).trans (by linarith only [hz',hf])
  intro K b σ c V' g k I hu hd
  rcases A.complete I with rfl|rfl|rfl
  · exact False.elim (hc K b σ c _ I.full hu (hd.mono_right subset_union_left))
  · exact .inr (mem_singleton_self _)
  cases b
  · have ha := (H.need K false σ c).2 hu
    exact False.elim (disjoint_left.mp hd H.right (mem_union_right _ (by simp [Y,Q,ha])))
  exact .inl (hDue K σ c _ (mem_singleton_self _) hu)

theorem exterior_cap19 (C : ColorPlan G F) (e : Sym2 V) : C.exteriorPrice19 e ≤ 303/4 := by
  have hp : 116 * rate (C.fullTriangles e).card + 71/4 ≤ 303/4 := by
    linarith only [duo_rate_cap (C.fullTriangles e).card]
  simpa [exteriorPrice19] using (Rat.cast_le (K := ℝ)).mpr hp

theorem exterior_five19 (he : (C.fullTriangles e).card ≤ 5) : C.exteriorPrice19 e ≤ 1183/16 := by
  have hp : 116 * rate (C.fullTriangles e).card + 71/4 ≤ 1183/16 := by
    have hx : rate 5 = 31/64 := by norm_num [rate,halfPow]
    linarith only [duo_rate he,hx]
  simpa [exteriorPrice19] using (Rat.cast_le (K := ℝ)).mpr hp

end
end Tuza.ColorPlan

