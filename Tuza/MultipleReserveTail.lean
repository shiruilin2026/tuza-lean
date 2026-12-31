import Tuza.MultipleReserveShort
import Tuza.CoverMixture

/-! # Joint price estimates for two exterior additions on the short demand -/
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

omit he hg in
theorem reserve_heads (hx : (C.exteriorBases s(v,x)).card = 0)
    (hy : (C.exteriorBases s(u,x)).card ≤ 2) :
    ∃ Z : (V → Bool) → Edges V,
      (∀ c, C.outerCovered s(u,x) c (Z c) ∧ C.outerCovered s(v,x) c (Z c)) ∧
      72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 117/2 := by
  refine ⟨fun c => C.takeOuter s(u,x) c ∪ C.takeOuter s(v,x) c,
    fun c => ⟨C.outer_hit _ _ subset_union_left,C.outer_hit _ _ subset_union_right⟩,?_⟩
  have hh := expect_le_expect (s := univ) fun c _ =>
    (show ((C.takeOuter s(u,x) c ∪ C.takeOuter s(v,x) c).card : ℚ) ≤
        (C.takeOuter s(u,x) c).card + (C.takeOuter s(v,x) c).card by exact_mod_cast card_union_le _ _)
  rw [expect_add_distrib] at hh
  simp only [outer_card] at hh
  obtain ⟨hf,he,_⟩ := A.arms h
  have hu := h.feasible.occupied_edges (IsFeasible.single_sub A.single he)
  have hv := h.feasible.occupied_edges (IsFeasible.single_sub A.single hf)
  have ht := outerTests_rate (C := C) h.feasible hv (n := 2) (by rw [A.two]; omega)
  have hs := outerTests_rate (C := C) h.feasible hu (n := 3) (by rw [A.short]; omega)
  norm_num [halfPow,mass] at ht hs
  linarith only [hh,ht,hs]

omit he hg A in
theorem reserve_hit {Z : (V → Bool) → Edges V}
    (hz : ∀ c, C.outerCovered s(u,x) c (Z c) ∧ C.outerCovered s(v,x) c (Z c))
    (I : C.Incidence (tri u v x) T e k) (hu : ¬ K.secured true σ c T)
    (he' : e = s(u,x) ∨ e = s(v,x)) : ¬Disjoint T (Z c) := by
  have hc : C.outerCovered e c (Z c) := he'.elim
    (fun he => he.symm ▸ (hz c).1) (fun he => he.symm ▸ (hz c).2)
  obtain ⟨ht,_,_,he,p,hp,r,hr,_,rfl⟩ := I
  have ha := BlockKit.unpaid_act hu he hp
  have ho := hr.resolve_right fun hm => hu ⟨_,by simp,.inr
    (K.paid_head h.feasible σ hm (Tuza.Requests.red_same ht c ha))⟩
  exact hc p hp r ho ht ha

theorem reserve_disposed (hb : (C.baseTriangles s(u,x)).card = 2)
    (hd : ∀ T ∈ C.basicTriangles s(u,x), X.dispDuty T)
    {Z : (V → Bool) → Edges V} {q : ℚ}
    (hz : ∀ c, C.outerCovered s(u,x) c (Z c) ∧ C.outerCovered s(v,x) c (Z c))
    (hq : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ q) :
    X.TailClaim K P D L i (↑(q+77/2 : ℚ)) := by
  obtain ⟨hf,he',_⟩ := A.arms h
  obtain ⟨Y,hY,hp⟩ := (K.one_demand (h.feasible.occupied_edges (IsFeasible.single_sub A.single hf))).union
    (K.two_base_tail h A.single he' hb)
  let U : C.MarkBuy := fun b σ c => if b then Z c else Y c σ
  refine ⟨TicketSite.nil C (X.entry_single i),fun _ => X.noRequests,fun _ _ => U,?_,?_,
    fun j => False.elim (notMem_empty _ j.property)⟩
  · refine (add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr (TicketSite.nil C (X.entry_single i)).net_le)).trans ?_
    simp only [ClaimCost,TicketSite.nil_fee,Rat.cast_zero,add_zero,Fintype.expect_const,X.no_orders,
      zero_add]
    apply Rat.cast_le.mpr
    simp only [U,markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const]
    linarith only [hq,hp]
  rintro w (_|_) σ c s T e k I _ hu ha
  · rw [he] at I
    by_cases ht : T ∈ C.basicTriangles s(u,x)
    · exact .inl ⟨rfl,hd _ ht⟩
    exact False.elim (hY c σ T e k I (by
      rcases where_paid hg I with he|he
      · exact .inr ⟨he,(A.short_list (he ▸ I.full)).resolve_left ht⟩
      exact .inl he) hu ha)
  rw [he] at I
  exact False.elim (reserve_hit h K hz I hu (where_paid hg I) ha)

omit he hg in
theorem reserve_duty (hc : ¬X.AllowedHeads i (C.basicTriangles s(u,x))) :
    ∀ T ∈ C.basicTriangles s(u,x), X.dispDuty T := by
  unfold AllowedHeads Cleared at hc
  push Not at hc
  obtain ⟨T,ht,e,k,I,_,⟨j,_,_,hm,hd⟩,_⟩ := hc
  obtain ⟨g,r,J⟩ := at_single h.feasible I.1 I.2.1 (X.entry_single j) hm
  intro R hr
  obtain rfl := card_le_one.mp A.short.le _ ht _ hr
  exact ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_filter.mp hh).2 _ hd⟩,g,r,J,hd⟩

end RegularIndex
end
end Tuza.ColorPlan
