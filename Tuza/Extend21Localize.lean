import Tuza.Extend21Region

/-! # A local payment at any single of contact width at most eighteen -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests
variable (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V) {p : ℝ}

include h in
theorem localize21 (B : X.MarkClaim K P D L i p)
    (hs : C.cutWidth21 (X.entry i) ≤ 18) :
    X.LocalMarkClaim P K D L i p := by
  obtain ⟨R,Q,A,hp,ha,hf⟩ := B
  let U := R.region21
  have hU : U.card ≤ 21 := (R.width21 h.feasible).trans (by omega)
  have hx : Cut.Reads 21 (fun c : V → Bool => fun j : U => c j) :=
    ⟨U,hU,fun c d hh => funext fun j => hh j j.property⟩
  choose Y hy hY using fun w s σ => hx.cheapest (A w s true σ)
  let B : JointDraw V → Draw (ContactIndex V) → C.MarkBuy :=
    fun w s b σ => if b then Y w s σ else A w s false σ
  refine ⟨R,Q,B,(fun w s b σ c => (B w s b σ c).card),?_,?_,?_,hf⟩
  · intro w s
    exact (MarkBound.exact_size (A := B w s) (C := C)
      (fun σ => (hy w s σ).map Finset.card)).relax le_rfl (by norm_num)
  · refine le_trans (add_le_add ?_ le_rfl) hp
    refine expect_le_expect fun w _ => ?_
    rw [← X.tallyPrice_exact P Q A]
    refine expect_le_expect fun s _ => add_le_add ?_ le_rfl
    unfold tallyWeight
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl
    exact expect_le_expect fun c _ => expect_le_expect fun σ _ =>
      Nat.cast_le.mpr (hY w s σ c).1
  intro w b σ c s T e k I hd hn hu
  cases b
  · exact ha w false σ c s T e k I hd hn hu
  obtain ⟨d,he,hb⟩ := (hY w s σ c).2
  have hc : ∀ v ∈ U, d v = c v := fun v hv => congrFun he ⟨v,hv⟩
  have hT : T ∈ C.activeContacts21 (X.entry i) := mem_filter.mpr ⟨I.1,⟨_,_,I⟩,hd⟩
  have ht := R.same21 hT hc K σ
  have hu' : Disjoint T (A w s true σ d) := hb ▸ (show Disjoint T (Y w s σ c) from hu)
  rw [← R.due21 h.feasible hT hc]
  exact ha w true σ d s T e k I hd (fun h => hn (ht.mp h)) hu'


include h

theorem pending_width21 (hu : i ∈ X.localClaimPending) (hs : C.cutWidth21 (X.entry i) ≤ 18) :
    i ∈ X.claimPending := by
  refine mem_filter.mpr ⟨(mem_filter.mp hu).1,fun ha => (mem_filter.mp hu).2 ?_⟩
  exact fun K P L => X.localize21 h P K _ _ (ha K P L) hs

theorem pending_nine21 (hu : i ∈ X.localClaimPending)
    (hs : (C.activeContacts21 (X.entry i)).card ≤ 9) : i ∈ X.claimPending :=
  X.pending_width21 h hu (width_le_twice21.trans (by omega))

include hi in
theorem obstruction_width21 (hu : i ∈ X.localClaimPending) :
    X.ClaimObstruction i ∨ (18 < C.cutWidth21 (X.entry i) ∧
      9 < (C.activeContacts21 (X.entry i)).card ∧ 21 < (contactVertices G (X.entry i)).card) := by
  by_cases hh : i ∈ X.claimPending
  · exact .inl (X.claim_obstruction h hi hh)
  exact .inr ⟨lt_of_not_ge fun hs => hh (X.pending_width21 h hu hs),
    lt_of_not_ge fun hs => hh (X.pending_nine21 h hu hs),(X.local_claim_cases h hu).resolve_left hh⟩

end
end Tuza.ColorPlan.RegularIndex
