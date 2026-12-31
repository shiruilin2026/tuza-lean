import Tuza.SupplyDouble

/-! # Permission to use either a released edge or a promised basic contact -/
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




def Auxiliary (E : Edges V) (b : Bool) (T : Edges V) : Prop :=
  (∃ a ∈ E, a ∈ T) ∨ (b = false ∧ ∃ j ∈ X.givers, X.Gives j T)

variable {E : Edges V}

def Assisted (E : Edges V) (i : Fin (singleCount F)) (z : ℝ) :=
  ∃ (R : C.TicketSite (X.entry i)) (Q : JointDraw V → X.Orders)
    (A : JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    (𝔼 w, X.ClaimCost P Q A w) + R.netFee ≤ z ∧
      (∀ w b σ c s T e k, C.Incidence (X.entry i) T e k →
        ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (A w s b σ c) →
        X.Auxiliary E b T ∨ C.BasicClaim b T ∨ R.Due T b c ∨
          (X.fulfills i T (Q w) b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
            if X.Near D i T then b = false ∨ ¬X.Delegates D (L w) i T else X.grants i T b s))) ∧
      (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)

variable {z y : ℝ}

theorem assist_mark (A : X.MarkClaim K P D L i y) (hy : y ≤ z) :
    X.Assisted K P D L E i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := A
  exact ⟨R,Q,A,(add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr R.net_le)).trans (hq.trans hy),
    fun w b σ c s T e k I hd hn hh => .inr (hA w b σ c s T e k I hd hn hh),hR⟩


theorem assist_shared (A : X.SharedClaim K P D L E i z) : X.Assisted K P D L E i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := A
  exact ⟨R,Q,A,hq,fun w b σ c s T e k I hd hn hh =>
    (hA w b σ c s T e k I hd hn hh).imp_left Or.inl,hR⟩

theorem assist_net (A : X.NetClaim K P D L (fun _ _ _ _ _ _ => False) i z) :
    X.Assisted K P D L E i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := A
  refine ⟨R,Q,A,hq,?_,hR⟩
  intro w b σ c s T e k I hd hn hh
  exact .inr (((hA w).2 b σ c s T e k I hd hn hh).resolve_left (by rintro ⟨_,_,hf⟩; exact hf))

theorem assist_opposite {b : Bool} (hb : b = false) (J : X.BasicOpposite i T j) :
    X.Auxiliary E b T ∨ C.BasicClaim b T := by
  obtain ⟨_,_,hj,f,k,I,hk⟩ := J
  by_cases hs : X.entry j ∈ C.scarceSites
  · exact .inr ⟨hb,⟨X.entry j,hs⟩,f,k,I,hk⟩
  have hr : j ∈ X.reserveSites := mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_filter.mp hh).2 _ hj⟩
  have hg : X.Gives j T := ⟨f,k,I,hk,hj⟩
  exact .inl (.inr ⟨hb,j,mem_filter.mpr ⟨hr,hs,T,hg⟩,hg⟩)

end
end Tuza.ColorPlan.RegularIndex
