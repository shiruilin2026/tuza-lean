import Tuza.MultipleReserveCount
import Tuza.MultipleReservePrices
import Tuza.DuoSingleBuy

/-! # Matching or two simultaneous red-edge savings on the long exterior-free demand -/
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


theorem reserve_two_colors (hx : (C.exteriorBases s(v,x)).card = 0)
    (hy : (C.exteriorBases s(u,x)).card = 2)
    (ho : ∀ T ∈ C.basicTriangles s(v,x), X.DuoBlocks i T) (hn : i ∉ X.matchedSites) :
    X.MarkPageBill K P D L i (381/4) := by
  obtain ⟨T,R,hne,hl⟩ := card_eq_two.mp A.two
  have ht : T ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  have hr : R ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  obtain ⟨hf,he',hd⟩ := A.arms h
  rw [←he] at hf he'
  obtain ⟨b,t,rfl,hT,H,J⟩ := X.reserve_forced h hinj hf he' hd hy.ge ht (ho _ ht) hn
  obtain ⟨a,r,rfl,hR,H',J'⟩ := X.reserve_forced h hinj hf he' hd hy.ge hr (ho _ hr) hn
  have htr : t ≠ r := by
    rintro rfl
    exact hne ((partner_of_same_red hT hR) ▸ rfl)
  obtain ⟨Z,hZ,hq⟩ := A.two_shared_buy h hx hy H J H' J' htr
  obtain ⟨Y,hY,hp⟩ := A.home h hinj hg K
  refine X.finish_bill K P D L (TicketSite.nil C (X.entry_single i))
    (fun j => (notMem_empty _ j.property).elim) (fun b σ c => if b then Z c else Y c σ)
    (X.empty_bill K P D L i) ?_ ?_
  · rintro (_|_) σ c T e k I hd hu ha
    · rw [he] at I hd
      exact False.elim (hY c σ T e k I hd hu ha)
    rw [he] at I
    exact False.elim (reserve_hit h K hZ I hu (where_paid hg I) ha)
  simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const,TicketSite.nil_fee,
    Rat.cast_zero,add_zero]
  have hh : 72 * (𝔼 c, ((Z c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ, ((Y c σ).card : ℚ)) ≤
      381/4 := by linarith only [hp,hq,tail_cap C s(v,x) s(u,x)]
  simpa using (Rat.cast_le (K := ℝ)).mpr hh

theorem reserve_zero_cases' (hx : (C.exteriorBases s(v,x)).card = 0) :
    X.ThreePrices i 97 97 67 ∨ X.ThreePrices i (385/4) (385/4) 78 ∨ i ∈ X.matchedSites := by
  rcases X.reserve_zero_cases h hinj he A hg hx with H|H|⟨_,hy,_,ho⟩
  · exact .inl H
  · exact .inr (.inl H)
  right
  by_cases hn : i ∈ X.matchedSites
  · exact .inr hn
  left
  refine X.shared_three ?_ (fun K P _ => X.multiple_bases h K P _ _ he A hg)
  intro K P Z
  apply X.claim_mark
  obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.reserve_two_colors h hinj K P X.paidSitesAll (X.selectedRule Z)
    he A hg hx hy ho hn
  exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩

end RegularIndex
end
end Tuza.ColorPlan
