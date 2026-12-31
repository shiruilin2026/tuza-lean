import Tuza.Direct16Conditional
import Tuza.Direct16Linked

/-! ## §16. Payment on a multiple-addition row

Both eligible alternatives in the late partition use the same receipt.
Its only hypotheses beyond the row data are the list and price conditions
for the actual permissions and transfers. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


theorem of_multiple16 (he : X.entry i = tri u v x) (D : C.MultipleLengths u v x)
    (h₀ : C.fullTriangles s(u,v) = ∅) (B : C.Primary s(u,x) p r)
    (hp : SinglePartner F (tri u v x) {s(u,x),p,r}) :
    eligible16 (X := X) (i := i) ⟨u,v,x,he,D,h₀⟩ := by
  intro _ T ht
  rw [he]
  exact (B.singleton D.short ht).symm ▸ hp

theorem of_many16 (he : X.entry i = tri u v x) (D : C.MultipleLengths u v x)
    (h₀ : C.fullTriangles s(u,v) = ∅) (hc : 3 ≤ (C.baseTriangles s(u,x)).card) :
    eligible16 (X := X) (i := i) ⟨u,v,x,he,D,h₀⟩ := by
  intro hh
  change (C.baseTriangles s(u,x)).card = 2 at hh
  omega

variable {gates : Head16 V} {debit : Edges V → ℚ} {I : Finset (Edges V)}

include h hi
theorem body16 (he : A.eligible16) (hI : I ⊆ A.receive16) :
    Nonempty (A.Core16 K P I) := by
  by_cases hl : A.Linked
  · exact A.linked16 h hi K P he hl
  by_cases hh : A.High
  · exact A.high16 h hi K P hh hI
  by_cases hs : A.single16
  · exact A.low16 h hi K P ⟨hh,hl⟩ hs hI
  exact A.conditional16 h hi K P he ⟨hh,hl⟩ hs hI

theorem pay16 (he : A.eligible16) (D : A.Terms16 gates debit I) :
    Nonempty (A.Receipt16 K P gates debit I) := by
  obtain ⟨B⟩ := A.body16 h hi K P he D.listed
  obtain ⟨H⟩ := A.payment16 h hi K P he D
  exact ⟨B.finish H⟩


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
