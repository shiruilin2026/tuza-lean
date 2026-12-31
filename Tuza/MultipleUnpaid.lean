import Tuza.MultipleSponsored

/-! # The only remaining configurations under sponsorship (§16) -/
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
variable (M : Contract C)

def UnpaidArm (f : Sym2 V) := ∀ T ∈ C.basicTriangles f, ¬X.SponsoredHead D M T

variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)
    (hm : ∀ w s b c T, ¬M i w s b c T) (hs : X.ProtectedEnds D M i)
include h hinj he A hg hm hs

theorem prepaid_single (hS : C.OnlySingles (tri u v x) s(u,x))
    (ha : C.sideCount s(v,x) s(u,x) ≤ 3 ∨
       C.sideCount s(v,x) s(u,x) ≤ 4 ∧
       ¬(X.UnpaidArm D M s(v,x) ∧ X.UnpaidArm D M s(u,x))) :
    X.NetClaim K P D L M i 86 := by
  obtain ⟨T,R,Y,Z,hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
  obtain ⟨W,hw⟩ := card_eq_one.mp A.short
  have ht := X.long_end h D M he A hs (T := T) (by rw [hl]; simp)
  have hr := X.long_end h D M he A hs (T := R) (by rw [hl]; simp)
  have hw' : W ∈ C.basicTriangles s(u,x) := by rw [hw]; simp
  have h1 := X.protected_pair D L M ht hr H.distinct
  have h2 := tail_cap C s(v,x) s(u,x)
  have h3 := X.protected_single D L M (i := i) (T := W)
    (hs _ (by rw [he]; exact (A.arms h).2.1) _ hw' (by rw [he]; exact hS _ hw'))
  refine X.net_raise K P D L M (X.low_net h hinj K P D L M he A hg hS hl H hw hm) ?_
  suffices X.lowCost D L M i s(v,x) s(u,x) T R W ≤ 86 by
    simpa using (Rat.cast_le (K := ℝ)).mpr this
  unfold lowCost
  rcases ha with h4|⟨h4,hn⟩
  · linarith only [h1,h2,h3,h4]
  by_cases hp : X.SponsoredHead D M W
  · rw [show X.oneDue D L M i W = 0 from ite_eq_left hp]
    linarith only [h1,h2,h4]
  have hh : X.SponsoredHead D M T ∨ X.SponsoredHead D M R := by
    by_contra! hh
    apply hn
    simp only [UnpaidArm,hl,hw,mem_insert,mem_singleton]
    grind only
  linarith only [X.paid_pair_nine D L M ht hr hh,h2,h3,h4]

theorem multiple_unpaid (hn : ¬X.NetClaim K P D L M i 86) :
    X.UnpaidArm D M s(v,x) ∧
    ((C.exteriorBases s(v,x)).card = 2 ∧ (C.exteriorBases s(u,x)).card = 2 ∧
       X.UnpaidArm D M s(u,x) ∨
     C.baseTriangles s(v,x) = ∅ ∧ 3 ≤ (C.exteriorBases s(u,x)).card ∧
       ((C.exteriorBases s(u,x)).card = 3 → ∃ p r, C.Primary s(u,x) p r ∧ C.OrdinarySpoke p)) := by
  obtain ⟨hxy,hy⟩ := A.counts h hinj
  have hh := card_le_card (show C.exteriorBases s(v,x) ⊆ C.baseTriangles s(v,x)
    from filter_subset ..)
  by_cases hg' : 3 ≤ (C.exteriorBases s(u,x)).card
  · have hb := A.no_base h hinj (hg'.trans hy)
    refine ⟨fun T ht hp => hn (X.high_paid h hinj K P D L M he A hg hm hs hg' ⟨T,ht,hp⟩),
      .inr ⟨hb,hg',?_⟩⟩
    intro h3
    refine (A.short_kind h).resolve_left ?_
    intro hS
    apply hn
    refine X.prepaid_single h hinj K P D L M he A hg hm hs hS (.inl ?_)
    rw [hb,card_empty] at hh
    rw [sideCount,card_exteriorOptions A.single (A.arms h).1,card_exteriorOptions A.single (A.arms h).2.1,
      h3,show (C.exteriorBases s(v,x)).card = 0 by omega]
    norm_num
  have hx : 2 ≤ (C.exteriorBases s(v,x)).card := by
    by_contra! hx
    exact hn (X.multiple_prepaid_low h hinj K P D L M he A hg hm hs (by omega) le_rfl (by omega))
  have hS : C.OnlySingles (tri u v x) s(u,x) := by
    refine (A.short_kind h).resolve_right ?_
    rintro ⟨p,r,H,hp⟩
    rw [←card_exteriorOptions A.single (A.arms h).1,A.spoke_no_outer h hinj H hp,card_empty] at hx
    omega
  have hc : X.UnpaidArm D M s(v,x) ∧ X.UnpaidArm D M s(u,x) := by
    by_contra hz
    apply hn
    refine X.prepaid_single h hinj K P D L M he A hg hm hs hS (.inr ⟨?_,hz⟩)
    rw [sideCount,card_exteriorOptions A.single (A.arms h).1,card_exteriorOptions A.single (A.arms h).2.1,
      show (C.exteriorBases s(u,x)).card = 2 by omega,show (C.exteriorBases s(v,x)).card = 2 by omega]
    norm_num
  exact ⟨hc.1,.inl ⟨by omega,by omega,hc.2⟩⟩

end RegularIndex
end
end Tuza.ColorPlan
