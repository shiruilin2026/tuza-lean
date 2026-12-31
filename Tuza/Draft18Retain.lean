import Tuza.Draft18Switch

/-! # Hits which persist through all substitutions in Section 18 -/
namespace Tuza.ColorPlan.TicketSheet
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {i : C.release} {j k : J}
    {A : C.TicketSheet J} {h : IsOptimal (triangles G) F} {U : A.Reserve}
    {ι : Type*} [Fintype ι] {S : A.Assembly ι}
    {X Y : C.MarkBuy} {x t : C.MarkTally} {d : ℕ} {n : ℝ}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {T : Finset (Sym2 V)} {e : Sym2 V}

omit [Fintype J] in
theorem same18 (hv : IsFeasible (triangles G) F) (hd : A.Separate)
    (hj : (A.row j).role = .both) (hk : (A.row k).role = .both)
    (he : (A.row j).demand = (A.row k).demand) : j = k := by
  have hb := hd j k hj hk he
  have hu := A.user j hv
  rw [hb] at hu
  apply A.at_pair j hv hb
  apply hu.demand_inj (A.user k hv) hv
  rw [← A.demand j hv,← A.demand k hv,hb] at he
  exact he

namespace Assembly.Settled18
variable (H : S.Settled18 h U X x d n Y t)
include H

theorem red18 (he : e ∉ extended G F) (ht : e ∈ T) (hx : e ∈ X b σ c) :
    ¬Disjoint T (Y b σ c) := by
  apply H.retained
  cases b
  · exact not_disjoint_iff.mpr ⟨_,ht,hx⟩
  refine ⟨e,ht,hx,?_⟩
  intro j _ hu
  obtain ⟨D,hD,hm⟩ := (A.row j).single
  exact (he (mem_union_left _ (IsFeasible.single_sub hD (hu ▸ hm)))).elim

theorem basic18 (he : C.BasicSpoke e T) (ht : e ∈ T) (hx : e ∈ X b σ c) :
    ¬Disjoint T (Y b σ c) := by
  apply H.retained
  cases b
  · exact not_disjoint_iff.mpr ⟨_,ht,hx⟩
  exact ⟨e,ht,hx,fun _ _ _ => .inr he⟩

theorem demand18 (hd : A.Separate) (hj : (A.row j).role = .both)
    (hx : (A.row j).demand ∈ X b σ c) :
    ¬Disjoint (A.row j).contact (Y b σ c) := by
  apply H.retained
  cases b
  · exact not_disjoint_iff.mpr ⟨_,(A.row j).mem_demand,hx⟩
  refine ⟨_,(A.row j).mem_demand,hx,?_⟩
  intro k hk he
  obtain rfl := same18 h.feasible hd hk.1 hj he
  exact .inl rfl

end Assembly.Settled18
end
end Tuza.ColorPlan.TicketSheet
