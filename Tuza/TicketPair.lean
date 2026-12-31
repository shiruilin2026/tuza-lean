import Tuza.TicketQuarter

/-! # Paired requests between two users of class D'

The common request has exterior edge uw. At the two singles ruv
and rwz the additions use distinct extra vertices outside r,u,w.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {r u w v z y d : V} {t t' : Bool} {e f e' f' : Sym2 V}

theorem TicketBase.no_single (A : C.TicketBase u w) (h : IsFeasible (triangles G) F)
    (B : TicketSingle F u w) : False := by
  obtain ⟨_,i,hi,hf,_⟩ := A
  obtain ⟨_,hs,he⟩ := B
  exact (mem_sdiff.mp (C.single_nonbase h hs he)).2 (mem_biUnion.mpr ⟨i,C.ordinary hi,hf⟩)

theorem TicketBase.not_outer (A : C.TicketBase u w) (h : IsFeasible (triangles G) F)
    (B : TicketOuter G F u w) : False :=
  B.out (mem_union_left _ (in_old_support (mem_sdiff.mp (A.blue h)).1))

theorem TicketBase.no_pair (A : C.TicketBase u y) (h : IsOptimal (triangles G) F)
    (B : C.TicketBase w y) (H : TicketOuter G F u w) : False := by
  have ht := triangle_mem G H.adj (B.adj h.feasible) (A.adj h.feasible).symm
  have heq : tri u w y = {s(u,y),s(w,y),s(u,w)} := by
    rw [book_sides]
    ext
    simp only [mem_insert,mem_singleton]
    tauto
  have ha := A.blue h.feasible
  have hb := B.blue h.feasible
  obtain ⟨_,i,hi,hf,_⟩ := A
  obtain ⟨_,j,hj,hg,_⟩ := B
  have hr : C.Red s(u,w) := .inl H.out
  by_cases hn : i = j
  · subst j
    have hh := C.red_inter h.feasible ht (by simp [tri] : s(u,w) ∈ _) hr (mem_filter.mp (C.ordinary hi)).1
    have hq := card_le_one.mp hh _ (mem_inter.mpr ⟨tip_edge _ _ _,fixed_subset _ hf⟩)
      _ (mem_inter.mpr ⟨by simp [tri],fixed_subset _ hg⟩)
    rw [Sym2.eq_iff] at hq
    have := H.adj.ne
    grind only
  exact C.no_two_books h ht heq (C.red_out h.feasible hr) ha hb (C.ordinary hi)
    (C.ordinary hj) hn (fixed_subset _ hf) (fixed_subset _ hg)

structure RequestPair (C : ColorPlan G F) (r u w v z : V) : Prop where
  first : {tri r u v} ∈ F
  second : {tri r w z} ∈ F
  ne : tri r u v ≠ tri r w z
  red : TicketOuter G F u w

/-- Demand and base are recorded explicitly. The extra bit is y
and the value t is required for activation relative to r. -/
inductive PairSide (C : ColorPlan G F) (r u w v : V) :
    V → Bool → Sym2 V → Sym2 V → Prop
  | left (y : V) (A : C.TicketUse r y u) : PairSide C r u w v y false s(r,u) s(r,y)
  | right (y : V) (A : C.TicketUse u y r) : PairSide C r u w v y true s(r,u) s(u,y)
  | shared (A : C.TicketUse v w u) : PairSide C r u w v v true s(v,u) s(v,w)

namespace RequestPair
variable (R : C.RequestPair r u w v z)
include R

theorem swap : C.RequestPair r w u z v := ⟨R.second,R.first,R.ne.symm,R.red.rev⟩

theorem demand : TicketSingle F r u := ⟨_,R.first,by simp [tri]⟩

theorem tip : TicketSingle F r v := ⟨_,R.first,tip_edge _ _ _⟩

theorem tips_ne (h : IsFeasible (triangles G) F) : v ≠ z := by
  rintro rfl
  apply R.ne
  exact singleton_injective (h.owner R.first R.second
    (by simpa using tip_edge r u v : s(r,v) ∈ support {tri r u v})
    (by simpa using tip_edge r w v))

theorem outside (A : C.PairSide r u w v y t e f) (h : IsFeasible (triangles G) F) :
    y ≠ r ∧ y ≠ u ∧ y ≠ w ∧ y ≠ z := by
  have hn (a) (ha : TicketSingle F r a) :
      (C.TicketBase r y ∨ TicketOuter G F r y) → y ≠ a := by
    rintro ht rfl
    exact ht.elim (fun hh => hh.no_single h ha) ha.no_outer
  cases A with
  | left y H =>
    exact ⟨(H.base.adj h).ne.symm,H.red.adj.ne,hn _ R.swap.demand (.inl H.base),hn _ R.swap.tip (.inl H.base)⟩
  | right y H =>
    exact ⟨H.red.adj.ne,(H.base.adj h).ne.symm,hn _ R.swap.demand (.inr H.red.rev),
      hn _ R.swap.tip (.inr H.red.rev)⟩
  | shared H =>
    have hd := tri_distinct ((h.valid _ R.first).subset (mem_singleton_self _))
    exact ⟨hd.2.2,hd.2.1.symm,(H.base.adj h).ne,R.tips_ne h⟩

theorem fresh (A : C.PairSide r u w v y t e f) (B : C.PairSide r w u z d t' e' f')
    (h : IsOptimal (triangles G) F) : y ≠ d := by
  have ha := R.outside A h.feasible
  have hb := R.swap.outside B h.feasible
  rintro rfl
  cases A with
  | shared H => exact hb.2.2.2 rfl
  | left y H =>
    cases B with
    | shared J => exact ha.2.2.2 rfl
    | left _ J => exact H.red.rev.no_triangle h J.red.rev R.red
    | right _ J => exact H.base.not_outer h.feasible J.red.rev
  | right y H =>
    cases B with
    | shared J => exact ha.2.2.2 rfl
    | left _ J => exact J.base.not_outer h.feasible H.red.rev
    | right _ J => exact H.base.no_pair h J.base R.red

end RequestPair
end Tuza.ColorPlan
