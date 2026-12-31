import Tuza.MultipleReserveAssist
import Tuza.MultipleReserveHalf

/-! # Ordinary prices when both long contacts are available on half the draws -/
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

include he A h hinj hg


theorem reserve_open_pair (hx : (C.exteriorBases s(v,x)).card = 0)
    (hy : (C.exteriorBases s(u,x)).card = 2)
    (ho : ∀ T ∈ C.basicTriangles s(v,x), X.OpenHalf D L i T) :
    X.MarkPageBill K P D L i (363/4) := by
  have H₁ := X.open_long_bill h hinj K P D L he A hy.ge ho
  have hv : C.basicTriangles s(u,x) ∪ C.exteriorBases s(u,x) ⊆ C.fullTriangles s(u,x) :=
    union_subset (C.basic_sub_full _) (fun _ ht => base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1)
  obtain ⟨Z,_,hc,hZ⟩ := duo_purchase h.feasible A.single (A.arms h).2.1 hv
  have hcost : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 63/2 := by
    have hh := card_union_le (C.basicTriangles s(u,x)) (C.exteriorBases s(u,x))
    rw [A.short] at hh
    refine hc.trans ((mul_le_mul_of_nonneg_left (duo_rate (b := 3) (by omega)) (by norm_num)).trans ?_)
    decide +kernel
  obtain ⟨Y,hY,hp⟩ := A.home h hinj hg K
  refine X.finish_bill K P _ _ (TicketSite.nil C (X.entry_single i))
    (fun j => (notMem_empty _ j.property).elim) (fun b σ c => if b then Z c else Y c σ) H₁ ?_ ?_
  · rintro (_|_) σ c T e k I hn hu hdis
    · rw [he] at I hn
      exact (hY c σ T e k I hn hu hdis).elim
    have hj := (I.at_outer h.feasible hu).1
    rw [he] at I
    rcases where_paid hg I with rfl|rfl
    · exact (hZ K σ c T (mem_union.mpr (hj.imp I.basic I.option)) hu hdis).elim
    exact .inr ⟨rfl,I.basic (hj.resolve_right fun H => notMem_empty _
      ((card_eq_zero.mp hx) ▸ I.option H))⟩
  simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const,TicketSite.nil_fee]
  have hh : 72 * (𝔼 c, ((Z c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ, ((Y c σ).card : ℚ)) +
      0 + 18 ≤ 363/4 := by linarith only [hp,hcost,tail_cap C s(v,x) s(u,x)]
  simpa using (Rat.cast_le (K := ℝ)).mpr hh


theorem reserve_lower (hx : (C.exteriorBases s(v,x)).card = 0)
    (hs : ¬((C.exteriorBases s(u,x)).card ≤ 1 ∧ C.OnlySingles (tri u v x) s(u,x)))
    (hn : i ∉ X.matchedSites)
    (hi' : i ∈ X.outsiders X.paidSitesAll)
    (Z : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers Z.red Z.spoke) :
    X.MarkPageBill K P X.paidSitesAll (X.reserveSelected Z N) i (183/2) := by
  by_cases hy : (C.exteriorBases s(u,x)).card ≤ 1
  · obtain ⟨p,r,B,hb⟩ := (A.short_kind h).resolve_left (fun hh => hs ⟨hy,hh⟩)
    obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.reserve_one_spoke h hinj K P X.paidSitesAll
      (X.reserveSelected Z N) he A hg B hb hy
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  by_cases hb : 3 ≤ (C.baseTriangles s(u,x)).card
  · exact X.reserve_few h hinj K P _ _ he A hg hx (by omega) (A.few hb).2
  have hy' : (C.exteriorBases s(u,x)).card = 2 := by have := (A.counts h hinj).2; omega
  obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.reserve_open_pair h hinj K P X.paidSitesAll
    (X.reserveSelected Z N) he A hg hx hy' (fun _ => X.reserve_half h hinj Z N hi' he A hn hy')
  exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩

end RegularIndex
end
end Tuza.ColorPlan
