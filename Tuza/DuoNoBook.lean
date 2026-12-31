import Tuza.ClaimClique
import Tuza.TripleReduction
import Tuza.UnsharedExterior

/-! # Sites left after page selection in graphs without extended books -/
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


open scoped Classical

variable (hn : ∀ f d, ¬ ExtendedBook G f d)
include hn h

theorem no_book_key (hs : {S} ∈ F) (he : e ∈ S) (H : C.BaseKey e k) : False := by
  obtain ⟨f,d,r,J,_,_,ht⟩ := H
  exact hn _ _ (J.extended_book h hs he ht (by simp) (by simp))

theorem no_book_base (hs : {S} ∈ F) (he : e ∈ S) (ht : T ∈ C.baseTriangles e) : False := by
  obtain ⟨ht,f,d,r,J,_,rfl⟩ := C.mem_baseTriangles.mp ht
  exact hn _ _ (J.extended_book h hs he ht (by simp) (by simp))

include hi
theorem no_book_disp (hs : {S} ∈ F) (hd : C.Dispensable S T) : False := by
  obtain ⟨_,P,R,hP,_⟩ := hd
  obtain ⟨o,_,hc,f,q,d,H⟩ := (C.structured h hi).2 _ hs P R hP
  obtain ⟨u,hu⟩ := card_pos.mp (hc.symm ▸ Nat.zero_lt_two :
    0 < ((univ : Finset S).erase o).card)
  have ha := H.calls u (mem_erase.mp hu).1
  exact hn _ _ (ha.extended_book h H.single u.property (hP.2 u).1
    (by rw [H.eq]; simp) (by rw [H.eq]; simp))

theorem no_book_wait (hw : C.WaitsForTail S T) : False := by
  obtain ⟨_,hs,_,_,_,_,_,_,_,hd⟩ := hw
  exact no_book_disp h hi hn hs hd

theorem no_book_obstacle (H : C.ShortObstacle S) : False := by
  rcases H with ⟨_,_,_,hw|hw⟩|⟨_,_,hw⟩|⟨_,_,_,_,_,_,_,_,_,_,hw⟩ <;>
    exact no_book_wait h hi hn hw

namespace RegularIndex
variable (X : C.RegularIndex)

theorem no_book_short (hu : i ∈ X.pagePending) :
    ∃ e f g k p, C.ThirdGrowth (X.entry i) e f g k ∧ C.fullTriangles g = ∅ ∧
      C.Primary f p k ∧ SinglePartner F (X.entry i) {f,p,k} := by
  obtain ⟨_,_,hind,_,hK,_⟩ := X.pending_facts (X.page_pending_sub hu)
  rcases X.reduce_page h hi hu with H|⟨_,_,_,_,_,A,_,T,hT⟩|⟨e,f,g,r,t,A⟩|
      ⟨_,_,_,_,_,_,_,A,B,_⟩|⟨_,_,_,_,A,_⟩|⟨e,f,g,k,p,A,hg,hb,B,hp⟩
  · exact (no_book_obstacle h hi hn H).elim
  · exact (no_book_base h hn A.single A.long hT).elim
  · have ho : ∀ p ∈ X.entry i, ∀ a, ¬C.ExteriorOption p a :=
      fun _ hp _ hA => no_book_key h hn A.single hp hA.2
    by_cases he : r = t
    · subst t
      exact (hind (.common A ho)).elim
    by_cases hg : C.fullTriangles g = ∅
    · exact (hind (.empty A hg ho)).elim
    rcases A.different_cases h he (nonempty_iff_ne_empty.mpr hg) with H|H <;>
      exact (no_book_key h hn A.single A.third H).elim
  · exact (no_book_base h hn A.single B.edge B.member).elim
  · obtain ⟨T,hT⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) A.bases)
    exact (no_book_base h hn A.single (A.arms h).2.1 hT).elim
  refine ⟨e,f,g,k,p,A,hg,B,hp.resolve_left ?_⟩
  intro hsp
  obtain ⟨_,_,_,_,_,J,_⟩ := A.spoke_outside h hg hb B hsp hK
  exact no_book_base h hn A.single J.edge J.member

end RegularIndex
end
end Tuza.ColorPlan
