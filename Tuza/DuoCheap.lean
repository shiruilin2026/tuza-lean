import Tuza.DuoHigh

/-! # A discounted demand can overrun its price only at a distant opponent -/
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


variable {α x y u v : V}

namespace DoubleOption
variable (D : C.DoubleOption α x y u v) (J : C.PriorityJoin (tri α x y) T f g t)
    (B : C.SideBase T g k b m s) (hs : s ∈ extended G F)
    (hf : s(α,x) ≠ f)
include h hi D J B hs hf

theorem first_kept : Retained t b s s(x,u) s(α,u) := by
  by_contra hn
  obtain ⟨l,hv⟩ := D.xv.base
  obtain ⟨d,hu⟩ := D.yu.base
  have A := D.flip.left h.feasible hf hv
  have R := D.alternative J B.contact h.feasible hn
  have hc := J.flip.retained_clash h hi B A D.xv.red.rev.out R.join
    ⟨ne_of_mem_of_not_mem hs J.outer,R.fixed.symm,R.base.symm⟩
    (fun _ hB hd => False.elim ((A.ord_input h J.left).no_zone h.feasible hB hd))
  have he := B.call.same_if_clash h hi hu (C.calls_free h.feasible hv)
    hc ((D.paired h hi hv hu).clashes h.feasible) (D.collision J B.contact h.feasible hn).1
    (by simp : u ∈ _)
  apply hn
  refine ⟨D.red_out J h.feasible,(ne_of_mem_of_not_mem hs D.xu.red.rev.out).symm,?_⟩
  rw [he]
  have hh := D.different h.feasible
  simp only [ne_eq,Sym2.eq_iff] at *
  grind only

theorem no_mark_left : False := by
  obtain ⟨_,cu⟩ := D.xu.base
  obtain ⟨_,cv⟩ := D.xv.base
  have A := D.left h.feasible hf cu
  have U := D.flip.left h.feasible hf cv
  have ha := D.first_kept h hi J B hs hf
  have hu := D.flip.first_kept h hi J B hs hf
  have hst := ne_of_mem_of_not_mem hs J.outer
  have hc := J.flip.retained_clash h hi B A D.xu.red.rev.out ha.join ⟨hst,ha.fixed.symm,ha.base.symm⟩
    (fun _ hB hd => False.elim ((A.ord_input h J.left).no_zone h.feasible hB hd))
  have hc' := J.flip.retained_clash h hi B U D.xv.red.rev.out hu.join ⟨hst,hu.fixed.symm,hu.base.symm⟩
    (fun _ hB hd => False.elim ((U.ord_input h J.left).no_zone h.feasible hB hd))
  exact Clashes.meet h.feasible (C.calls_free h.feasible B.call) hc.flip hc'.flip
    (A.apart h hi U D.xu.red.rev.out D.xv.red.rev.out D.red_ne)

omit B hs hf in
theorem no_mark : ¬ C.SideMarked T g := by
  rintro ⟨k,hk,hkg,s,⟨b,m,q,hb,htag,hq,ht⟩,hs⟩
  have H : C.SideBase T g k b m q := ⟨hk,hkg,ht,hb,hq⟩
  have hh : q ∈ extended G F :=
    by_contra fun hv => hv ((C.tag_exterior hv htag).symm ▸ hs)
  by_cases he : s(α,x) = f
  · rw [tri_swap_last] at J
    exact D.swap.no_mark_left h hi J H hh (he ▸ (D.different h.feasible).symm)
  exact D.no_mark_left h hi J H hh he

end DoubleOption

include h hi in
theorem no_discount_priority (J : C.PriorityJoin S T e f r)
    (hd : C.DuoLarge S e ∨ C.DuoDouble S) (hs : T ∈ C.scarceSites) : ¬ C.FanPriority T f := by
  rcases hd with ⟨k,g,s,t,D,he⟩|⟨α,x,y,u,v,rfl,D⟩
  · have M : C.MultipleHigh S e k r :=
      .from_count D.single D.left D.ef (D.other_empty h.feasible) (.inl he)
    exact M.no_priority h hi J hs
  have hr := (duo_rigid h hi J (.inr ⟨_,_,_,_,_,rfl,D⟩)).2
  exact fun hp => D.no_mark h hi J (hr.marked_base h J.flip hs hp)

namespace RegularIndex
variable (X : C.RegularIndex)
include h hi

theorem duo_discount_far (A : C.DuoDuty (X.entry i) T o)
    (hp : o.price < 9) (hu : o.price < X.duoCharge i T) :
    X.duoCharge i T = 9 ∧
      ∃ j ∈ X.outsideSites, j ≠ i ∧ X.entry j ∉ X.paidSitesAll ∧ ∃ f e r,
        C.PriorityJoin (X.entry j) (X.entry i) f e r ∧ T = {f,e,r} ∧
        ¬C.Dispensable (X.entry j) T ∧ C.DuoProtected (X.entry j) f r ∧
        ¬shortLaw C (X.entry j) f e r ∧
        (X.entry j ∈ C.scarceSites → ¬C.FanPriority (X.entry j) f) := by
  obtain ⟨_,_,j,hj,hji,f,e,r,J,ht,H⟩ := X.duo_opponent h hi A hu
  obtain ⟨hd,hD,hP,hK,hF⟩ := H.resolve_left fun H => not_le.mpr hp H.1
  have hn := no_discount_priority h hi J.flip (hd.imp And.right And.right)
  obtain ⟨hf,hq⟩ := hF.resolve_right fun H => hn H.1 H.2.1
  exact ⟨hq,_,hj,hji,hf,_,_,_,J,ht,hD,hP,hK,hn⟩

theorem duo_discount_cap (A : C.DuoDuty (X.entry i) T o) (hp : o.price < 9) :
    X.duoCharge i T ≤ 9 := by
  by_cases hu : o.price < X.duoCharge i T
  · exact (X.duo_discount_far h hi A hp hu).1.le
  exact (le_of_not_gt hu).trans hp.le

end RegularIndex
end
end Tuza.ColorPlan
