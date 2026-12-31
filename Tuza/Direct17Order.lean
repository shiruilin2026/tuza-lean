import Tuza.Direct17Individual

/-! ## §17. Regular orders at the exceptional and the dispensable contacts -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {J : Type j} [Fintype J] {A : C.TicketSheet J} {D : A.Reserve}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
variable {h : IsOptimal (triangles G) F} {hi : C.DistinctInputs}
    {P : X.Plans} {D₀ : Direct20.Policy X} {L : Groups X} {R₀ : Direct20.Book D₀ h K P}
    {O : L.other → Omission V} {q : L.other → ℝ}

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {E : Finset (Fin (singleCount F))} {N : Edges V → Tuza.Requests.Neighbor}
    {W₀ : Wire X} {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}

theorem regular_guard (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (hr : X.ToRegular i T) : ¬C.Dispensable (X.entry i) T := by
  obtain ⟨z,e,f,r,J,ht⟩ := hr
  obtain ⟨_,A⟩ := (X.site z).exists_regular h hi
  exact C.guard h hi A J.second J.ne (not_disjoint_iff.mpr ⟨_,by rw [ht];simp,J.left⟩)

theorem ExteriorTarget {z : X.sites} (H : X.Target i T z e g r)
    (hr : T ∈ Direct17.special C f t) (he : f ∈ X.entry i)
    (h : IsOptimal (triangles G) F) : f = g ∧ t = r := by
  obtain ⟨hb,hm,ho⟩ := mem_filter.mp hr
  obtain ⟨ht,p,_,q,hq,hT⟩ := C.mem_basicTriangles.mp hb
  obtain ⟨W,heq⟩ := H
  have hr' : q = r := by
    have hh : q ∈ ({e,g,r} : Edges V) := by rw [←heq,hT];simp
    rw [mem_insert,mem_insert,mem_singleton] at hh
    exact (hh.resolve_left (ne_of_mem_of_not_mem
      (mem_union_left _ (IsFeasible.single_sub W.first W.left)) hq).symm).resolve_left
      (ne_of_mem_of_not_mem (mem_union_left _ (IsFeasible.single_sub W.second W.right)) hq).symm
  subst q
  have J : C.PriorityJoin (X.single z) (X.entry i) e g r :=
    ⟨W.first,W.second,W.left,W.right,hq,W.triad⟩
  refine ⟨X.join_right h J he (by rw [←heq,hT];simp),?_⟩
  rw [heq,mem_insert,mem_insert,mem_singleton] at hm
  exact (hm.resolve_left (ne_of_mem_of_not_mem
    (mem_union_left _ (IsFeasible.single_sub J.left J.first)) ho).symm).resolve_left
    (ne_of_mem_of_not_mem (mem_union_left _ (IsFeasible.single_sub J.right J.second)) ho).symm

variable {q₀ : ℚ}
theorem exceptional_order (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (P : X.Plans) (A : Exceptional C (X.entry i) f t q₀)
    (ht : T ∈ Direct17.special C f t) :
    ∃ Q : X.Orders, X.totalOrders P Q ≤ ((if X.ToRegular i T then q₀ else 0 : ℚ) : ℝ) ∧
      X.fulfills i T Q true := by
  by_cases hr : X.ToRegular i T
  case neg =>
    exact ⟨X.noRequests,by simp [hr,X.no_orders],fun z e f r J => (hr ⟨z,e,f,r,J⟩).elim⟩
  rw [ite_eq_left hr]
  obtain ⟨z,e,g,r,J⟩ := hr
  obtain ⟨_,_,_,_,_,_,_,B,H,U,ho,hp⟩ := A.exists_data
  obtain ⟨rfl,rfl⟩ := ExteriorTarget J ht B.first h
  obtain ⟨Q,hQ,hq⟩ := B.regular_order h hi H U J.1.swap ho X P z rfl
  refine ⟨Q,hp.symm ▸ hQ,?_⟩
  intro z' e' f' r' J' w
  obtain ⟨rfl,rfl,rfl,rfl⟩ := X.targets_unique h hi J J'
  exact hq w

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
