import Tuza.DuoCommonCost

/-! # The discounted purchases hit all remaining head contacts -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}
open Tuza.Requests
open scoped Classical

namespace DoubleOption
omit [Fintype V] [DecidableEq V] in
theorem shared_swap (α x y u v : V) (p q : Sym2 V) :
    shared α x y u v p q = shared α y x u v q p := by
  ext c
  unfold shared
  tauto

omit [Fintype V] in
theorem purchase_swap (α x y u v : V) (p q : Sym2 V) :
    purchase α x y u v p q = purchase α y x u v q p := by
  funext c
  unfold purchase
  rw [shared_swap α x y u v,shared_swap α x y v u,union_comm]

omit [Fintype V] in
theorem buys_left {c : V → Bool} (α x y u v : V) (p q r : Sym2 V)
    (hT : T = {s(α,x),p,r} ∧ act s(α,x) p c ∨
      T = {s(α,x),s(x,u),s(α,u)} ∧ act s(α,x) s(x,u) c ∨
      T = {s(α,x),s(x,v),s(α,v)} ∧ act s(α,x) s(x,v) c) :
    ¬Disjoint T (purchase α x y u v p q c) := by
  unfold purchase
  split
  next hu =>
    rcases hT with ⟨_,ha⟩|⟨rfl,_⟩|⟨_,ha⟩
    · exact False.elim (hu.1 ha)
    · simp
    exact False.elim (hu.2.2.2.2.1 ha)
  split
  next hv =>
    rcases hT with ⟨_,ha⟩|⟨_,ha⟩|⟨rfl,_⟩
    · exact False.elim (hv.1 ha)
    · exact False.elim (hv.2.2.2.2.1 ha)
    simp
  have hh : s(α,x) ∈ T ∧ active α x u v p c := by
    rcases hT with ⟨rfl,hp⟩|⟨rfl,hp⟩|⟨rfl,hp⟩ <;> exact ⟨by simp,_,by simp,hp⟩
  exact not_disjoint_iff.mpr ⟨_,hh.1,mem_union_left _ (by simp [hh.2])⟩

include h hi in
theorem cover {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    (M : C.DoubleOption α x y u v) (A : C.Primary s(α,x) p r) (q : Sym2 V)
    (D : C.ShortDuo S s(α,x) s(α,y) g r s)
    (I : C.Incidence S T s(α,x) k) (hn : ¬K.secured true σ c T) :
    ¬Disjoint T (purchase α x y u v p q c) := by
  have he := C.single_edge_blue h.feasible D.single D.left
  apply buys_left α x y u v p q r
  rcases (I.at_outer h.feasible hn).1 with B|B
  · obtain rfl := A.singleton D.count_first (I.basic B)
    exact .inl ⟨rfl,BlockKit.unpaid_act hn he A.trial.blue⟩
  right
  rcases C.base_pair_limit h hi D.single D.left D.right D.ef B.2
      (M.swap.has_left h.feasible).2 (M.swap.flip.has_left h.feasible).2 M.red_ne with rfl|rfl
  · have ht : {s(α,x),s(x,u),s(α,u)} ∈ triangles G := by
      rw [←tri_edges,tri_rotate]
      exact M.xu.triangle h.feasible
    obtain rfl := I.at_given B.1 ht
    exact .inl ⟨rfl,BlockKit.unpaid_act hn he (M.xu.base.blue h.feasible)⟩
  have ht : {s(α,x),s(x,v),s(α,v)} ∈ triangles G := by
    rw [←tri_edges,tri_rotate]
    exact M.xv.triangle h.feasible
  obtain rfl := I.at_given B.1 ht
  exact .inr ⟨rfl,BlockKit.unpaid_act hn he (M.xv.base.blue h.feasible)⟩

end DoubleOption
end
end Tuza.ColorPlan
