import Tuza.MultipleReserveZero
import Tuza.MultipleShared

/-! # Charging the short basic contact on both branches -/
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


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)

include he A h hg

theorem reserve_sharing {q : ℝ}
    (H : X.PartialBill K P D L i (fun _ U => U ∈ C.basicTriangles s(u,x)) q) :
    X.PartialBill K P D L i (fun _ T => ¬∃ a ∈ releasedEdges C, a ∈ T) (49+q) := by
  obtain ⟨Z,_,hz,hZ⟩ := duo_purchase h.feasible A.single (A.arms h).1 (C.basic_sub_full _)
  rw [A.two,show 72 * rate 2 = 27 by decide +kernel] at hz
  have hf := h.feasible.occupied_edges (IsFeasible.single_sub A.single (A.arms h).1)
  have hh : (𝔼 c, ((longCross s(v,x) c).card : ℚ)) = 1/2 := by
    rw [← Cut.edge_half hf false]
    apply expect_congr rfl
    intro c _
    cases hh : Cut.same c s(v,x) <;> simp [longCross,crossing,hh]
  let U : SplitPurchase V := fun b _ c => if b then Z c else longCross s(v,x) c
  have hm : Tuza.Requests.bill U ≤ 49 := by
    simp only [Tuza.Requests.bill,Tuza.Requests.price,Fintype.expect_const,U]
    rw [branches (fun b => 𝔼 c, (((if b then Z c else longCross s(v,x) c)).card : ℚ))]
    simp only [Bool.false_eq_true,↓reduceIte,hh]
    linarith only [hz]
  obtain ⟨Q,B,hq,hB⟩ := H
  refine ⟨Q,fun w b s c => U b s c ∪ B w b s c,?_,?_⟩
  · have hu := expect_le_expect (s := univ) fun w _ => bill_union U (B w)
    rw [expect_add_distrib,Fintype.expect_const] at hu
    have hu' := (Rat.cast_le (K := ℝ)).mpr hu
    have hm' := (Rat.cast_le (K := ℝ)).mpr hm
    rw [Rat.cast_add] at hu'
    push_cast at hm'
    linarith only [hm',hu',hq]
  intro w b σ c s T e k I hd hu ha hn
  have I' := I
  rw [he] at I'
  have no_base {e} (ht : T ∈ C.baseTriangles e) : False := hn (released_hit ht)
  rcases where_paid hg I' with rfl|rfl
  · exact hB w b σ c s T _ k I hd hu (ha.mono_right subset_union_right)
      ((A.short_list I.full).resolve_right no_base)
  exfalso
  cases b with
  | false =>
    exact disjoint_left.mp ha I.demand_mem (mem_union_left _ (by
      have hc : crossing s(v,x) c := (I.unpaid hu).1
      simp [U,longCross,hc]))
  | true =>
    rcases (I.at_outer h.feasible hu).1 with hk|hk
    · exact hZ K σ c T (I.basic hk) hu (ha.mono_right subset_union_left)
    exact no_base (mem_exteriorBases.mp (I.option hk)).1

theorem reserve_bill {q : ℝ}
    (hb : (C.baseTriangles s(u,x)).card = 2)
    (hx : (C.exteriorBases s(v,x)).card = 0)
    (hs : C.OnlySingles (tri u v x) s(u,x))
    (H : X.PartialBill K P D L i (fun _ U => U ∈ C.basicTriangles s(u,x)) q) :
    X.MarkPageBill K P D L i (79+q) := by
  obtain ⟨hf,he',_⟩ := A.arms h
  have ht := all_lights A.single he' (hs.free h.feasible A.single he')
  rw [card_exteriorOptions A.single he',←he] at ht
  obtain ⟨R,_,hr,hfee,hd⟩ := TicketSite.light_receipt h.feasible (X.entry_single i) ht.1
  obtain ⟨Y,hY,hq⟩ := (K.one_demand (h.feasible.occupied_edges (IsFeasible.single_sub A.single hf))).union
    (K.two_base_tail h A.single he' hb)
  have hv : C.basicTriangles s(v,x) ∪ C.exteriorBases s(v,x) ⊆ C.fullTriangles s(v,x) :=
    union_subset (C.basic_sub_full _) (fun _ ht => base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1)
  obtain ⟨Z,_,hc,hZ⟩ := duo_purchase h.feasible A.single hf hv
  have hcost := hc.trans (mul_le_mul_of_nonneg_left
    (duo_rate (card_union_le _ _)) (by norm_num))
  rw [A.two] at hcost
  refine X.finish_bill K P D L R hr.safe (fun b σ c => if b then Z c else Y c σ)
    H ?_ ?_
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

  have hfee' : R.fee ≤ 27/2 := by
    rw [hfee]
    have hle : ((C.exteriorBases s(u,x)).card : ℚ) ≤ 2 := by
      exact_mod_cast (card_le_card (show C.exteriorBases s(u,x) ⊆ C.baseTriangles s(u,x)
        from filter_subset ..)).trans hb.le
    linarith only [hle]
  rw [hx,add_zero,show 72 * rate 2 = 27 by decide +kernel] at hcost
  simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const]
  have hh : 72 * (𝔼 c, ((Z c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ, ((Y c σ).card : ℚ)) +
      R.fee ≤ 79 := by linarith only [hq,hfee',hcost]
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hh' ⊢
  exact add_le_add_left hh' _

include hinj in
theorem reserve_short_sharing
    (hs : C.OnlySingles (tri u v x) s(u,x))
    (hc : X.AllowedHeads i (C.basicTriangles s(u,x))) :
    X.PartialBill K P D L i (fun _ T => ¬∃ a ∈ releasedEdges C, a ∈ T) 67 := by
  have hh : X.PartialBill K P D L i (fun _ U => U ∈ C.basicTriangles s(u,x)) 18 := by
    obtain ⟨T,ht⟩ := card_eq_one.mp A.short
    have hm : T ∈ C.basicTriangles s(u,x) := by rw [ht]; simp
    simp only [ht,mem_singleton]
    exact X.both_single h hinj K P D L hm (by rw [he]; exact (A.arms h).2.1)
      (by rw [he]; exact hs _ hm) (hc _ hm)
  simpa only [show (49:ℝ)+18 = 67 by norm_num] using X.reserve_sharing h K P D L he A hg hh

end RegularIndex
end
end Tuza.ColorPlan
