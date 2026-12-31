import Tuza.UnsharedOutsider

/-! # Exact split and transfer obstructions to the 86-unit U payment -/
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

open Credits (halfPow bit)
variable {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}
    {R : Finset (Edges V)} (Q : X.Orders)

structure UBarrier (j : Fin (singleCount F)) (l k : Sym2 V) : Prop where
  block : ¬ X.AddedReceiver j l k
  noGiant : ¬ X.GiantLong j l
  noM : ¬ C.AtM (X.entry j) l
  noY : ¬ C.AtY (X.entry j) l
  noBC : ¬ C.PriorityBC (X.entry j) l
  noL : ∀ e s, ¬ C.PriorityL (X.entry j) l e s
  noP : ¬ C.PriorityP (X.entry j) l
  opposite : j ∉ X.further ∨ (j ∈ X.further ∧ X.UOutside j ∧ X.UOpposite j l k)

def USplit (i : Fin (singleCount F)) (f r t : Sym2 V) :=
  ∃ j ∈ X.outsideSites, X.entry j ∉ X.paidSitesAll ∧ ∃ l k,
    C.PriorityJoin (X.entry i) (X.entry j) f l k ∧ k ≠ r ∧ k ≠ t ∧
    {f,l,k} ∈ X.splitsLong X.paidSitesAll i f ∧ ¬C.Dispensable (X.entry j) {f,l,k} ∧
    X.UBarrier j l k

def UObstacle (Z' : C.KLabels X.shortMembers) (i : Fin (singleCount F)) (f r d t : Sym2 V) :=
  X.USplit i f r t ∨ ∃ T ∈ C.basicTriangles f, ¬C.Dispensable (X.entry i) T ∧
    ¬ X.ToRegular i T ∧ ∃ w, X.UTransfer Z' w i f r d t T

variable (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f p b d t) (ho : t ∉ extended G F)
    (Z' : C.KLabels X.shortMembers)
include h hi A J ho

theorem u_split_iff :
    ¬ X.LocalSplits X.paidSitesAll i f r t ↔ X.USplit i f r t := by
  constructor
  · intro hn
    unfold LocalSplits at hn
    push Not at hn
    obtain ⟨j,hj,hd,l,k,W,hnd,hkr,hkt,hn⟩ := hn
    have Y := W.common h.feasible
    have H : C.Tag k k := .inl ⟨W.outer,rfl⟩
    have ha := Y.at_first h.feasible H
    have hb := Y.swap.at_first h.feasible H
    rw [insert_comm] at hb
    have hne : j ≠ i := fun he => Y.ne (congrArg X.entry he.symm)
    have hm := X.no_partner_regular h ha hj hne (X.incident_meets hb)
    have hh : ¬ X.Near X.paidSitesAll i {f,l,k} :=
      fun hN => hd ((X.near_iff h _ ha hne hb).mp hN)
    refine ⟨j,hj,hd,l,k,W,hkr,hkt,mem_filter.mpr ⟨C.mem_basicTriangles.mpr
      ⟨W.contact,l,C.single_nonbase h.feasible W.right W.second,k,W.outer,rfl⟩,hm,hh,hnd⟩,
      fun hD => A.guard_addition h hi Y W.outer hD J.edge J.other (J.exterior ho),
      hn,fun H => hn (X.giant_receiver h H k),W.giant_no_M h A J hkr hkt,
      W.giant_no_Y h hi A,W.giant_no_BC h hi A J hkr hkt,fun _ _ => W.giant_no_L h hi A J ho,
      W.giant_no_P h hi A J ho,?_⟩
    by_cases hf : j ∈ X.further
    · have H := X.u_outside hf hd
      exact .inr ⟨hf,H,X.u_opposite h hi hf H W hn⟩
    exact .inl hf
  rintro ⟨j,hj,hd,l,k,W,hkr,hkt,ht,_,H⟩ hL
  exact H.block (((hL j hj hd _ _ W (mem_filter.mp ht).2.2.2).resolve_left hkr).resolve_left hkt)

theorem u_obstacle_iff :
    ¬ X.LocalDuty X.paidSitesAll (X.selectedRule Z') i f r t ↔ X.UObstacle Z' i f r d t := by
  unfold LocalDuty UObstacle
  rw [not_and_or,X.u_split_iff h hi A J ho]
  apply or_congr_right
  push Not
  constructor
  · rintro ⟨T,ht,hd,hr,w,hw⟩
    exact ⟨T,ht,hd,hr,w,(X.transfer_iff h hi A J ho ht).mp hw⟩
  rintro ⟨T,ht,hd,hr,w,hw⟩
  exact ⟨T,ht,hd,hr,w,(X.transfer_iff h hi A J ho ht).mpr hw⟩

end
end Tuza.ColorPlan.RegularIndex
