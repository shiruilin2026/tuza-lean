import Tuza.MultipleReserveBound
import Tuza.HeadMix

/-! # A conditional payment for the marked member of a pair of short bases -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}



namespace BlockKit
variable (K : C.BlockKit)

include h in
theorem fine_two_base_tail (hs : {S} ∈ F) (he : e ∈ S) (hd : e ≠ f)
    (hn : (C.baseTriangles e).card = 2) (hy : (C.exteriorBases e).card ≤ 1) :
    K.TailBudget S (fun f _ T => f = e ∧ T ∈ C.baseTriangles e) (44/3) := by
  obtain ⟨R,hR,hR'⟩ := not_subset.mp (show ¬ C.baseTriangles e ⊆ C.exteriorBases e by
    intro hsub
    have := card_le_card hsub
    omega)
  obtain ⟨T,hT⟩ := card_eq_one.mp (show ((C.baseTriangles e).erase R).card = 1 by
    rw [card_erase_of_mem hR, hn])
  have hh : C.baseTriangles e = {R,T} := by
    rw [← hT, insert_erase hR]
  have ht : T ∈ C.baseTriangles e := by rw [hh]; simp
  obtain ⟨ht,a,d,r,H,hr,rfl⟩ := C.mem_baseTriangles.mp ht
  obtain ⟨hu,b,l,s,J,hs',rfl⟩ := C.mem_baseTriangles.mp (id hR)
  have hm : s ∈ C.marks := hs'.resolve_left fun ho => hR'
    (mem_exteriorBases.mpr ⟨hR,s,by simp,ho⟩)
  have ha := H.blue h.feasible
  have hb := J.blue h.feasible
  have hblue := C.single_edge_blue h.feasible hs he
  let A : (V → Bool) → Edges V := fun c => if act e a c then {e} else ∅
  let B := K.payMark e b s (fun c => ¬act e a c)
  refine ⟨fun c σ => A c ∪ B σ c,?_,?_⟩
  · rintro c σ W g k I ⟨rfl,hw⟩ hu' hd'
    obtain ⟨hl,hr'⟩ := disjoint_union_right.mp hd'
    have hn' : ¬act g a c := fun hact => disjoint_left.mp hl I.demand_mem (by simp [A,hact])
    rw [hh,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · have ha' := BlockKit.unpaid_act hu' hblue hb
      have hs : s ∉ K.buy false σ c := fun hh => hu' ⟨s,by simp,.inr hh⟩
      exact disjoint_left.mp hr' I.demand_mem
        ((K.mark_hits (s := s) (P := fun c => ¬act g a c) hn' ha').resolve_left hs)
    exact hn' (BlockKit.unpaid_act hu' hblue ha)
  have hcost : (𝔼 c, 𝔼 σ, ((A c ∪ B σ c).card : ℚ)) ≤
      (𝔼 c, ((A c).card : ℚ)) + (𝔼 c, 𝔼 σ, ((B σ c).card : ℚ)) := by
    rw [← expect_add_distrib]
    refine expect_le_expect fun c _ => ?_
    rw [← Fintype.expect_const (ι := C.B → Fin 3) ((A c).card : ℚ),← expect_add_distrib]
    exact expect_le_expect fun σ _ => by exact_mod_cast card_union_le _ _
  have hact : (𝔼 c, ((A c).card : ℚ)) = 1/4 := by
    have heq (c) : ((A c).card : ℚ) = bit (act e a c) := by by_cases h : act e a c <;> simp [A,h]
    simp only [heq]
    exact Tuza.Requests.activation ht
  have hz := K.solo_mark h.feasible (show C.Trial e a from ⟨ha,_,hr,ht⟩)
    (show C.SideBase S f e b l s from ⟨he,hd,hu,J,hs'⟩) hm
  unfold B at hcost ⊢
  linarith only [hcost, hact, hz]

end BlockKit

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hx : 1 ≤ (C.exteriorBases s(v,x)).card)

include he A h hinj

include hg hx in
theorem pooled_fine {q P' : ℚ} (hb : (C.baseTriangles s(u,x)).card = 2)
    (hy : (C.exteriorBases s(u,x)).card ≤ 1)
    (H : C.OnlySingles (tri u v x) s(u,x) →
      X.PartialBill K P D L i (fun _ U => U ∈ C.basicTriangles s(u,x)) (↑q : ℝ))
    (hp : 72 * rate (2 + (C.exteriorBases s(v,x)).card) + 110/3 +
      (C.exteriorBases s(u,x)).card * (27/4) + q ≤ P') :
    X.MarkPageBill K P D L i (↑P' : ℝ) := by
  obtain ⟨hf,he',hdiff⟩ := A.arms h
  have hs : C.OnlySingles (tri u v x) s(u,x) := by
    refine (A.short_kind h).resolve_right ?_
    rintro ⟨p,r,H,hp⟩
    rw [←card_exteriorOptions A.single hf,A.spoke_no_outer h hinj H hp,card_empty] at hx
    omega
  have ht := all_lights A.single he' (hs.free h.feasible A.single he')
  rw [card_exteriorOptions A.single he',←he] at ht
  obtain ⟨R,_,hr,hfee,hd⟩ := TicketSite.light_receipt h.feasible (X.entry_single i) ht.1
  obtain ⟨Y,hY,hq⟩ := (K.one_demand (h.feasible.occupied_edges (IsFeasible.single_sub A.single hf))).union
    (K.fine_two_base_tail h A.single he' hdiff hb hy)
  have hv : C.basicTriangles s(v,x) ∪ C.exteriorBases s(v,x) ⊆ C.fullTriangles s(v,x) :=
    union_subset (C.basic_sub_full _) (fun _ ht => base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1)
  obtain ⟨Z,_,hc,hZ⟩ := duo_purchase h.feasible A.single hf hv
  have hcost := hc.trans (mul_le_mul_of_nonneg_left
    (duo_rate (card_union_le _ _)) (by norm_num))
  rw [A.two] at hcost
  refine X.finish_bill K P D L R hr.safe (fun b σ c => if b then Z c else Y c σ)
    (H hs) ?_ ?_
  · intro b σ c T e k I hn hu hdis
    have hh := I
    rw [he] at hh
    by_cases hshort : T ∈ C.basicTriangles s(u,x)
    · exact .inr hshort
    cases b
    · exact (hY c σ T e k hh (by
        rcases where_paid hg hh with he|he
        · exact .inr ⟨he,(A.short_list (he ▸ I.full)).resolve_left hshort⟩
        exact .inl he) hu hdis).elim
    have hj := (I.at_outer h.feasible hu).1
    rcases where_paid hg hh with rfl|rfl
    · exact .inl (hd K σ c _ (I.option (hj.resolve_left fun hk => hshort (I.basic hk))) hu)
    exact (hZ K σ c T (mem_union.mpr (hj.imp I.basic I.option)) hu hdis).elim
  have hfee' : R.fee ≤ (C.exteriorBases s(u,x)).card * (27/4) := by
    rw [hfee]
  simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const]
  have hh : 72 * (𝔼 c, ((Z c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ, ((Y c σ).card : ℚ)) +
      R.fee + q ≤ P' := by linarith only [hq,hfee',hp,hcost]
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hh' ⊢
  exact hh'


include hg in
theorem reserve_positive_fine (hout : i ∈ X.outsiders X.paidSitesAll)
    (hx : 1 ≤ (C.exteriorBases s(v,x)).card) :
    X.ReservePrices i 93 93 67 ∨ X.ReservePrices i 94 94 58 := by
  by_cases hj : (C.exteriorBases s(v,x)).card = 1 ∧ (C.exteriorBases s(u,x)).card = 2
  · exact .inr (X.reserve_of_positive h hinj hout ⟨_,_,_,he,A,hg,hj⟩)
  left
  have hs : C.OnlySingles (tri u v x) s(u,x) := by
    refine (A.short_kind h).resolve_right ?_
    rintro ⟨p,r,H,hp⟩
    rw [←card_exteriorOptions A.single (A.arms h).1,A.spoke_no_outer h hinj H hp,card_empty] at hx
    omega
  apply X.reserve_of_supply
  intro K P Z
  suffices hh : X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i 93 from
    ⟨hh,X.assist_mark K P _ _ hh le_rfl,X.reserve_assisted h hinj K P _ _ he A hg hs⟩
  apply X.claim_mark
  by_cases hx2 : 2 ≤ (C.exteriorBases s(v,x)).card
  · obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.linked_payment h hinj K P Z he A hg hx2
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  have hb : (C.baseTriangles s(u,x)).card = 2 := by
    by_contra hh
    have hc : 3 ≤ (C.baseTriangles s(u,x)).card := by have := A.bases; omega
    have hw := card_le_card (show C.exteriorBases s(v,x) ⊆ C.baseTriangles s(v,x)
        from filter_subset ..)
    rw [A.no_base h hinj hc,card_empty] at hw
    omega
  obtain ⟨hh,hy⟩ := A.counts h hinj
  have hm := X.pooled_fine h hinj K P X.paidSitesAll (X.selectedRule Z) he A hg
    (by omega) hb (by omega) (q := 18) (P' := 93)
    (fun hs => by
      simpa using X.pooled_short h hinj K P X.paidSitesAll (X.selectedRule Z) he A (by omega) hs)
    (by rw [show (C.exteriorBases s(v,x)).card = 1 by omega,
        show (C.exteriorBases s(u,x)).card = 1 by omega]; decide +kernel)
  simpa using hm



end RegularIndex
end
end Tuza.ColorPlan
