import Tuza.Draft19Prices

/-! ## The actual Z and G sites after the common-red grouping

The long purchase, including the nominal contribution of a G ticket, leaves
the prescribed short budget. An unpaid incidence is either that ticket or
an active old short contact. All remaining requests have a single partner. -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}

structure Front (C : ColorPlan G F) (S : Edges V) (red : Sym2 V) where
  e : Sym2 V
  f : Sym2 V
  g : Sym2 V
  k : Sym2 V
  solo : Bool
  first : C.Primary e f red
  second : C.Primary g k red
  left : e ∈ S
  right : g ∈ S
  diff : e ≠ g
  wantsLeft : solo = false → ∃ U, C.PriorityJoin S U e f red
  wantsRight : ∃ U, C.PriorityJoin S U g k red
  ticket : C.TicketSite S
  long : C.MarkBuy
  late : ∀ j, (ticket.request j).role = .late ∧ (ticket.request j).paired = false
  reads : ∀ σ, Cut.Reads 8 (long true σ)
  cap : markBill (C := C) long + ticket.fee + allowed solo ≤ 86
  covers : ∀ (K : C.BlockKit) b σ c T p q, C.Incidence S T p q →
    ¬ K.secured b σ c T → Disjoint T (long b σ c) →
    ticket.Due T b c ∨ (T = {e,f,red} ∧ act e f c) ∨ (T = {g,k,red} ∧ act g k c)

theorem fronts (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (W : C.LatePair S e r) : Nonempty (Front C S r) := by
  cases W with
  | @fan a x y u Z =>
    obtain ⟨U,V,J,L,_⟩ := Z.requests h
    have hn := (tri_distinct ((h.feasible.valid _ Z.single).subset (mem_singleton_self _))).2.1
    let Y := Tuza.Requests.long Unit s(x,y)
    refine ⟨s(a,x),s(x,u),s(a,y),s(y,u),false,Z.primary h,Z.flip.primary h,
      J.first,L.first,by rw [ne_eq,Sym2.eq_iff]; grind only,
      fun _ => ⟨_,J⟩,⟨_,L⟩,TicketSite.nil C Z.single,fun b _ => Y b (fun _ => 0),
      fun j => False.elim (notMem_empty _ j.property),
      fun _ => (long_local _ _ _).mono (by decide),?_,?_⟩
    · rw [LatePair.fixed_cost Y (by intros; rfl),TicketSite.nil_fee,
        show Tuza.Requests.bill Y = 58 from long_bill Unit hn.symm]
      norm_num [allowed]
    intro K b σ c T p q I hu hd
    rcases Z.lengths.contact_cases h Z.single I with ⟨rfl,rfl⟩|rfl|⟨rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,BlockKit.unpaid_act hu I.2.2.2.1 (Z.primary h).trial.blue⟩)
    · exact (disjoint_left.mp hd I.demand_mem (mem_buy (I.unpaid hu).1)).elim
    exact .inr (.inr ⟨rfl,BlockKit.unpaid_act hu I.2.2.2.1 (Z.flip.primary h).trial.blue⟩)
  | @grows a x y u v A =>
    let solo := decide (C.baseTriangles s(x,y) = ∅)
    have hL : LatePair.LongAccount C (tri a x y) s(x,y) s(a,u) (86 - allowed solo) := by
      by_cases ht : C.baseTriangles s(x,y) = ∅
      · exact (A.no_ticket h ht).mono (by norm_num [allowed,solo,ht])
      obtain ⟨T,hT⟩ := nonempty_iff_ne_empty.mpr ht
      exact (A.with_ticket h hi hT).mono (by norm_num [allowed,solo,ht])
    obtain ⟨P,Y,hP,hY,hp,hc⟩ := hL
    obtain ⟨d,hd,hf,hk,ht,hu⟩ := A.one.paired_red h.feasible
    obtain rfl : u = d := by simp only [Sym2.eq_iff] at hd; grind only
    refine ⟨s(a,x),s(x,u),s(a,y),s(y,u),solo,⟨ht,hf,A.one.first.basic.1⟩,
      ⟨hu,hk,A.one.second.basic.1⟩,A.one.left,A.one.right,A.one.fg,?_,A.second_request h,
      P,Y,hP,hY,le_sub_iff_add_le.mp hp,?_⟩
    · intro hs
      obtain ⟨T,hT⟩ := nonempty_iff_ne_empty.mpr (of_decide_eq_false hs)
      exact A.first_request h hT
    intro K b σ c T p q I hn hd
    by_cases hr : s(a,u) ∈ T
    · exact .inr (A.old_short h I hn hr)
    refine .inl (hc K b σ c _ true T p q I hn (Subset.refl _) ?_ hd)
    unfold Cut.redPayment
    split <;> simp [hr]

namespace Front
variable (A : Front C S r)

def firstT := ({A.e,A.f,r} : Edges V)
def secondT := ({A.g,A.k,r} : Edges V)

theorem different (h : IsOptimal (triangles G) F) :
    A.firstT ≠ A.secondT :=
  A.first.red_diff h A.second A.ticket.single A.left A.right A.diff

/-- The exterior red is determined by the obligation, independent of which
of its two ends registers it. -/
theorem outside (ht : T = A.firstT ∨ T = A.secondT) :
    T \ occupied F = {r} := by
  have hn : r ∉ occupied F := fun h => A.first.outer (mem_union_left _ h)
  rcases ht with rfl|rfl
  · have he := IsFeasible.single_sub A.ticket.single A.left
    have hf := in_old_support (mem_sdiff.mp A.first.partner).1
    ext z
    simp only [firstT,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have hg := IsFeasible.single_sub A.ticket.single A.right
  have hk := in_old_support (mem_sdiff.mp A.second.partner).1
  ext z
  simp only [secondT,mem_sdiff,mem_insert,mem_singleton]
  grind only

end Front

end
end Tuza.ColorPlan.Draft19
