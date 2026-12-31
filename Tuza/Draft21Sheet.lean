import Tuza.Draft21Result
import Tuza.Draft19Assembly

/-! §21 on the joint sheet of §19. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {T : Edges V} {e f r : Sym2 V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
  {K : C.BlockKit} {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}

namespace DraftFamily
variable (A : X.DraftFamily K B) {i j : B}


variable {J : Type*} [Fintype J] {M : Draft19.Batch C J}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    (R : M.Setup h P)

theorem on_sheet (hs : ∀ i : B, X.entry i ∈ E)
    (hp : ∀ i : B, P ⟨X.entry i,hs i⟩ = (A.row i).ticket) : A.Registered R.A := by
  constructor
  · rintro ⟨i,j⟩
    have he : ∃ l, (P ⟨X.entry i,hs i⟩).request l = ((A.row i).ticket.request j) := by
      rw [hp i]
      exact ⟨j,rfl⟩
    obtain ⟨l,hl⟩ := he
    exact ⟨.inr ⟨⟨X.entry i,hs i⟩,l⟩, (R.other _ _).trans hl⟩
  rintro i (a|⟨j,l⟩) hr ht
  · rw [R.first,(M.use_spec h a).2.2.1] at hr
    contradiction
  rw [R.other] at hr ht
  have he : j = ⟨X.entry i,hs i⟩ := Subtype.ext (singleton_injective
    (h.feasible.owner (P j).single (X.entry_single i)
      (show ((P j).request l).demand ∈ support {j.val} by simpa using (P j).demand l)
      (by simpa using ht)))
  subst j
  have hv : ∀ l, ((P ⟨X.entry i,hs i⟩).request l).role ≠ .both := by
    rw [hp i]
    exact fun l => ((A.row i).roles.safe l).1
  exact hv l hr

theorem outside_sheet {m : Fin (singleCount F)} (hm : X.entry m ∉ E) :
    ∀ j, (R.A.row j).role = .both → (R.A.row j).demand ∉ X.entry m := by
  rintro (a|⟨j,l⟩) hr ht
  · rw [R.first,(M.use_spec h a).2.2.1] at hr
    contradiction
  rw [R.other] at ht
  have he := singleton_injective (h.feasible.owner (P j).single (X.entry_single m)
    (show ((P j).request l).demand ∈ support {j.val} by simpa using (P j).demand l)
    (by simpa using ht))
  exact hm (he ▸ j.property)

include hi in
theorem result (L : X.Plans) (A : X.DraftFamily K (Draft21.sites X))
    (hs : ∀ i : Draft21.sites X, X.entry i ∈ E)
    (hp : ∀ i : Draft21.sites X, P ⟨X.entry i,hs i⟩ = (A.row i).ticket)
    (ho : ∀ i ∈ Draft14.family X, X.entry i ∉ E) :
    ∃ Q Y u, ((A.ordinary h hi).route h hi (Draft21.outside X)).Combined L R.A h hi
      (Draft14.family X) (fun i T => splitRule (X.splitSide i) T) Q Y u :=
  Draft21.combined h hi X K L A (A.on_sheet h R hs hp) (fun i hi => outside_sheet h R (ho i hi))

end DraftFamily
end
end Tuza.ColorPlan.RegularIndex
