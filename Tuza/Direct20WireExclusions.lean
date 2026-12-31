import Tuza.Direct20WireRows
import Tuza.Direct20WireDuty
import Tuza.MultiplePriority

/-! ## §21. Transfer exclusions for the actual common contacts

The fixed join need not come from a priority group. This includes a
dispensable third-list or multiple-addition incidence. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}



open RegularIndex
namespace DraftDuty
variable (H : C.DraftDuty S T o) (J : C.PriorityJoin S R e f r)
include H h J

theorem nonrigid (ht : T = {e,f,r}) (ho : o ≠ .relaxed) : ¬C.DuoRigid S e r :=
  (H.witness h J (ht.trans (insert_comm _ _ _)) (J.common h.feasible).ne).resolve_left ho

include hi

theorem no_high (ht : T = {e,f,r}) (ho : o ≠ .relaxed) :
    ¬ C.MultipleHigh R f k r :=
  fun D => H.nonrigid h J ht ho (fun _ _ _ B hs hb => D.book_red h hi J.flip B hs hb)

theorem no_linked (ht : T = {e,f,r}) (ho : o ≠ .relaxed) :
    ¬ C.DoubleLinked R f k :=
  fun D => H.nonrigid h J ht ho (D.rigid h hi J.flip)

/-- The reductions from 9 to 7.5 and 6 imply the complete opposite
geometry, including the long M, Y, priority and short-arm exclusions. -/
theorem cheap_protected (ht : T = {e,f,r}) (hp : o.price < 9) :
    ¬C.Dispensable R T ∧ C.DuoProtected R f r ∧
      ¬ shortLaw C R f e r ∧ (R ∈ C.scarceSites → ¬ C.FanPriority R f) := by
  obtain ⟨x,hx,hT,hq⟩ := H.duty.basic
  obtain ⟨_,_,_,_,_,hT'⟩ := C.mem_basicTriangles.mp hT
  have hm : x ∈ ({e,f,r} : Edges V) := by rw [←ht,hT']; simp
  rw [mem_insert,mem_insert,mem_singleton] at hm
  have hxe : x = e := hm.resolve_right (fun he => he.elim
    (fun hh => disjoint_left.mp (J.separate h.feasible) hx (hh.symm ▸ J.second))
    (fun hh => J.outer (mem_union_left _ (IsFeasible.single_sub J.left (hh ▸ hx)))))
  subst x
  have hd := (hq.resolve_left (not_le.mpr hp)).imp And.right And.right
  obtain ⟨hn,hr⟩ := duo_rigid h hi J hd
  exact ⟨ht.symm ▸ hn,hr.protectedAt h J.flip,no_short_rule h hr J.flip,
    no_discount_priority h hi J hd⟩

end DraftDuty

include h hi in
theorem DraftRow.Guarded.transfer {A : DraftRow K S} (H : A.Guarded)
    (hT : T ∈ A.requests) (hp : A.offer.price ≤ 9)
    (J : C.PriorityJoin S R e f r) (ht : T = {e,f,r}) :
    ¬ C.Dispensable R T ∧ ∀ k, ¬ C.DoubleLinked R f k ∧ ¬ C.MultipleHigh R f k r := by
  have hm : ¬ Disjoint T R := not_disjoint_iff.mpr ⟨_,by rw [ht];simp,J.second⟩
  have ho : A.offer ≠ .relaxed := by
    intro he
    rw [he] at hp
    exact (by decide +kernel : ¬ Offer.relaxed.price ≤ 9) hp
  exact ⟨H.indispensable h hi J.left J.right (J.common h.feasible).ne.symm hT hm hp,
    fun _ => ⟨(A.duties T hT).no_linked h hi J ht ho,(A.duties T hT).no_high h hi J ht ho⟩⟩

namespace RegularIndex.Draft14.Direct20.Wire
variable {X : C.RegularIndex}

include h hi in
theorem guarded_charge (W : Wire X) (z : Call X T) {A : DraftRow K (X.entry z.i)}
    (H : A.Guarded) (hT : T ∈ A.requests) : W.charge h T ≤ A.offer.price :=
  W.duty h hi z (A.duties T hT) (fun ho => H T hT ho _ _ _ _ z.joined z.eq)

end RegularIndex.Draft14.Direct20.Wire

end
end Tuza.ColorPlan
