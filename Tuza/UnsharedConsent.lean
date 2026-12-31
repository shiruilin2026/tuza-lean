import Tuza.UnsharedSweep
import Tuza.MultiplePrepaid

/-! # Reading one synchronized draw at a giant site -/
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

variable (M : Contract C)
variable {v : CoinSet F} {w : JointDraw V} {s : Draw (ContactIndex V)} {z : ℝ}

open Credits (halfPow bit)
variable {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}
    {R : Finset (Edges V)} (Q : X.Orders)

theorem sweep_untied (hu : i ∈ X.uSites) (hn : ¬X.Near X.uBoundary i T) :
    X.sweepDraw v s T = s T := by
  apply dite_eq_right
  rintro ⟨l,j,_,hj,e,g,r,J,rfl⟩
  exact hn ⟨j,fun hh => hj (hh.symm ▸ hu),mem_image_of_mem _
    (mem_sdiff.mpr ⟨mem_univ _,hj⟩),not_disjoint_iff.mpr ⟨_,by simp,J.second⟩⟩

include h

theorem sweep_tied (H : X.UTie i j T) (hv : (v i).val < 36) :
    X.grants i T true (X.sweepDraw v s) := by
  rw [grants,splitRule,issued,X.sweepDraw_tie h H]
  unfold oriented
  cases he : X.splitSide i T <;> simp [allow,Fin.val_rev] <;> omega

theorem sweep_long (hu : i ∈ X.uSites) (hv : (v i).val < 36)
    (A : C.Giant (X.entry i) f g m a r j') (hd : ¬ C.Dispensable (X.entry i) T)
    (H : X.longPermit X.uBoundary uSilent Q i f w true s T)
    (ht : ¬ X.ToRegular i T) (hp : ¬ X.Near X.paidSitesAll i T) :
    X.grants i T true (X.sweepDraw v s) := by
  by_cases hm : X.Near X.uBoundary i T
  case neg =>
    have hh := H.2.2 ht
    rw [ite_eq_right hm] at hh
    simp only [grants,splitRule,issued,X.sweep_untied hu hm]
    exact hh
  obtain ⟨j,hj,hj',l,k,Y,he⟩ := X.split_opponent h X.paidSitesAll A
    (mem_filter.mpr ⟨H.1,ht,hp,hd⟩)
  subst T
  have I := (Y.common h.feasible).at_first h.feasible (.inl ⟨Y.outer,rfl⟩)
  have I' := (Y.common h.feasible).swap.at_first h.feasible (.inl ⟨Y.outer,rfl⟩)
  rw [insert_comm] at I'
  have hjd := (X.near_iff h _ I (fun hh => (Y.common h.feasible).ne
    (congrArg X.entry hh.symm)) I').mp hm
  obtain ⟨j',hju,heq⟩ := mem_image.mp hjd
  obtain rfl := X.entry.injective heq
  exact X.sweep_tied h (j := j') ⟨hu,(mem_sdiff.mp hju).2,_,_,_,Y,rfl⟩ hv

include hi

theorem sweep_buy (hu : i ∈ X.uSites) (hv : (v i).val < 36)
    (A : C.Giant (X.entry i) f g m a r j') (J : C.SideBase (X.entry i) f p b d t)
    (ho : t ∉ extended G F) (hp : X.ProtectedEnds X.paidSitesAll M i)
    (hm : ∀ w s b c T, ¬ M i w s b c T)
    {R : C.TicketSite (X.entry i)} {Y : C.MarkBuy}
    (hY : ∀ coin σ c T e k, C.Incidence (X.entry i) T e k → ¬ K.secured coin σ c T →
      Disjoint T (Y coin σ c) → R.Due T coin c ∨ ∃ l, C.Incidence (X.entry i) T f l) :
    X.SweepStep K X.paidSitesAll L M v i w R Q
      (fun s coin σ c => Y coin σ c ∪ X.uOwn Q i f w coin s c) := by
  refine ⟨fun coin _ c s T hh => False.elim (hm w s coin c T hh),?_⟩
  intro coin σ c s T e k I hd hn ha
  rcases hY coin σ c T e k I hn (ha.mono_right subset_union_left) with hh|⟨l,H⟩
  · exact .inr (.inr (.inl hh))
  obtain ⟨rfl,hx⟩ := X.u_own_permit h K Q H hd hn (ha.mono_right subset_union_right)
  have hs := A.single_partner h hx.1
  by_cases hN : X.Near X.paidSitesAll i T
  · exact .inl (hp f A.first T hx.1 hs (.inl hN) w s c)
  refine .inr (.inr (.inr ⟨hx.2.1,?_⟩))
  intro ht
  rw [ite_eq_right hN]
  refine ⟨(X.adjacent_iff h I hs ht).mpr ?_,X.sweep_long h Q hu hv A hd hx ht hN⟩
  have hc : X.AllowedHeads i (C.basicTriangles f) := by
    refine X.basic_guarded h rfl A.first ?_
    intro U e k W hk hd
    exact A.guard_addition h hi W hk hd J.edge J.other (J.exterior ho)
  intro hd'
  simpa [Near] using hc T hx.1 I hd hd'

end
end Tuza.ColorPlan.RegularIndex
