import Tuza.RegularReserve

/-! # Serving every basic contact at scarce sites in the fourth policy -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n b' l' s' : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {α x y z w u v : V}


open Credits (halfPow boundedNet requestNet)

include h hi in
theorem SplitBases.rebate_rule (A : C.SplitBases S f g m k l) (K : C.BlockKit)
    (hn : C.Drops S f) :
    ∃ R : K.WeakRule S f allDuty 116, R.basicTail := by
  obtain ⟨T,p,I,B,hd⟩ := hn
  obtain ⟨hk,hl⟩ := A.necessary h hi I hd
  by_cases hb : 1 ≤ (C.exteriorOptions g).card + (C.exteriorOptions m).card
  case neg =>
    have hg := card_eq_zero.mp (show (C.exteriorOptions g).card = 0 by omega)
    have hm := card_eq_zero.mp (show (C.exteriorOptions m).card = 0 by omega)
    refine A.offer_full h hi (K.cross_bid S (A.toScarce.active h).1)
      (A.closed_tail h hi B hk hl K hg hm) (fun _ _ _ _ _ _ => trivial) ?_
    norm_num [sideCount,hg,hm]
  obtain ⟨q,H,hq⟩ := A.side_price h hi B hk hl K 3 hb
  refine A.offer_full h hi (K.cross_bid S (A.toScarce.active h).1) H
    (fun _ _ _ _ _ _ => trivial) ?_
  unfold sideCount
  norm_num [boundedNet] at hq
  linarith only [hq]

include h in
theorem Scarce.rebate_two (A : C.Scarce S f g m) (K : C.BlockKit)
    (hm : C.fullTriangles m = ∅) : K.WeakPlan S f allDuty 116 := by
  refine A.assemble h (K.cross_bid S (A.active h).1) (A.two_cross h K hm)
    (C.no_lights S) true (.inl rfl) ?_ (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => .inl trivial) (by norm_num)
  have he := card_exteriorOptions (C := C) A.single A.last
  rw [empty_options h.feasible hm,card_empty] at he
  exact (card_eq_zero.mp he.symm).subset

include h hi in
theorem Scarce.rebate_plan (A : C.Scarce S f g m) (K : C.BlockKit)
    {a : ScarceRate} (B : C.PriceRow S f g m a) : K.WeakPlan S f allDuty 116 := by
  cases B with
  | direct D => exact (D K).restrict (by norm_num) (fun _ _ _ _ _ _ => trivial)
  | split k l E =>
    refine A.sides h (K.cross_bid S (A.active h).1) (K.ordinary_tail h hi A.single)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) ?_
    have hu := E.four h hi
    have hc : C.sideCount g m ≤ 4 := by
      unfold sideCount
      exact_mod_cast (show (C.exteriorOptions g).card + (C.exteriorOptions m).card ≤ 4 by omega)
    linarith only [hc]
  | P r hg hm _ hg' hm' =>
    exact (A.P_incoming h K hg hm hg' hm').restrict (by norm_num) (fun _ _ _ _ _ _ => trivial)
  | B _ hm | C3 _ hm | C4 _ hm | L _ _ hm _ => exact A.rebate_two h K hm

include h hi in
theorem ScarceTable.rebate_rule (Y : C.ScarceTable) (K : C.BlockKit) (i : C.scarceSites) :
    ∃ R : K.WeakRule i.val (Y.first i) allDuty 116, R.basicTail := by
  by_cases hd : C.Drops i.val (Y.first i)
  · obtain ⟨T,k,I,_,hu⟩ := id hd
    obtain ⟨_,_,A,_⟩ := (Y.face i).certificate h hi I hu
    exact A.rebate_rule h hi K hd
  obtain ⟨R⟩ := ((Y.face i).rebate_plan h hi K (Y.row i)).rule
  exact ⟨R,(Y.face i).basicTail hd R⟩

end
end Tuza.ColorPlan
