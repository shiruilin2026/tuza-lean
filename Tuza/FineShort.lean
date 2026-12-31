import Tuza.FinePrime
import Tuza.MultipleReserveFineCases

/-! # Refined short payments on each of the three covers -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}



include h hi

theorem fine_three (A : C.PrimeRule (X.entry i) T W e f r) :
    X.HeadPrices i ((X.shortTarget false i T : ℝ) - 1/4)
      ((X.shortTarget true i T : ℝ) - 1/4) 76 := by
  intro K P Z N
  exact ⟨X.paid_free K P _ _ (X.fine_prime h hi K P _ _ false A) _ (fun _ _ _ _ _ => id),
    X.fine_prime h hi K P _ _ true A, X.prime_covered h hi K P _ _ A⟩

theorem fine_growth (hu : i ∈ X.claimPending) (hn : i ∉ X.uSites)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (J : C.SideBase (X.entry i) e g q d t) (ho : t ∉ extended G F) :
    ∃ T W t, C.PrimeRule (X.entry i) T W e f t := by
  obtain ⟨K',P',L',hfail⟩ := X.unaffordable hu
  rcases X.third_bill h hi K' P' X.paidSitesAll (X.selectedRule L') A J ho with B|⟨rfl,hf⟩
  · exact False.elim (hfail (X.claim_mark K' P' _ _ B))
  obtain ⟨p,B⟩ := A.basic.primary
  rcases B.other h A.single A.second with H|H
  · exact False.elim (hn (X.giant_u hu (X.third_spoke_pending h hi hu A J B H hf)))
  have R := A.common_rule h B H hf J
  exact ⟨_,_,_,R⟩

theorem fine_single (hu : i ∈ X.claimPending) (hn : i ∉ X.uSites)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (hg : C.fullTriangles g = ∅) (hb : (C.baseTriangles f).card ≤ 1)
    (B : C.Primary f p r) (hp : C.OrdinarySpoke p ∨ SinglePartner F (X.entry i) {f,p,r}) :
    X.HeadPrices i (185/2) (163/2) 87 ∨
      ∃ T W t, C.PrimeRule (X.entry i) T W e f t := by
  rcases hp with H|H
  · exact False.elim (hn (X.giant_u hu (X.giant_pending h hi hu A hg hb B H)))
  by_cases hx : ∃ b d t, C.SideBase (X.entry i) e f b d t ∧ t ∉ extended G F
  · obtain ⟨b,d,t,J,ho⟩ := hx
    have R := A.same_rule h B H hg hb J ho
    exact .inr ⟨_,_,_,R⟩
  left
  intro K P Z M
  have H' := X.equal_heads (X.reserve_of_supply (X.assist_three (X.shared_three
    (fun K P _ => X.short_direct h K P _ _ A hg hb B hx)
    (fun K P _ => X.third_bases h K P _ _ A)))) K P Z M
  exact ⟨H'.1,X.fine_marked h hi K P _ _ A hg hb B H hx,H'.2.2⟩

end
end Tuza.ColorPlan.RegularIndex

