import Tuza.PlainShort

/-! # Distinguishing actual anchors from their neighbors -/
namespace Tuza
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T U : Edges V}
    {e f d r : Sym2 V} {g : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


def IsAnchor (G : SimpleGraph V) (S : Edges V) := ∃ f d, AnchoredAt G S f d

def AcrossAnchor (G : SimpleGraph V) (S : Edges V) :=
  ∃ U, IsAnchor G U ∧ Disjoint S U ∧
    ∃ T ∈ triangles G, ¬Disjoint S T ∧ ¬Disjoint U T

namespace ColorPlan
include h

theorem not_self_key (hn : ¬IsAnchor G S) (hs : {S} ∈ F)
    (he : e ∈ S) (H : C.BaseKey e k) : False := by
  obtain ⟨f,d,r,J,_,_,ht⟩ := H
  exact hn ⟨f,d,J.anchored_at h hs he ht (by simp) (by simp)⟩

theorem not_self_base (hn : ¬IsAnchor G S) (hs : {S} ∈ F)
    (he : e ∈ S) (ht : T ∈ C.baseTriangles e) : False := by
  obtain ⟨ht,f,d,r,J,_,rfl⟩ := C.mem_baseTriangles.mp ht
  exact hn ⟨f,d,J.anchored_at h hs he ht (by simp) (by simp)⟩


include hi

theorem wait_across (hs : {S} ∈ F) (hw : C.WaitsForTail S T) : AcrossAnchor G S := by
  obtain ⟨U,hu,hne,e,f,k,I,_,J,hd⟩ := hw
  have hh : Disjoint S U := by
    simpa only [Function.onFun,support_singleton] using
      h.feasible.disjoint hs hu (fun hh => hne (singleton_injective hh.symm))
  exact ⟨U,disp_anchored_at h hi hu hd,hh,T,I.1,not_disjoint_iff.mpr ⟨e,I.2.2.1,I.demand_mem⟩,
    not_disjoint_iff.mpr ⟨f,J.2.2.1,J.demand_mem⟩⟩

namespace RegularIndex
variable {i : Fin (singleCount F)} (X : C.RegularIndex) (hn : ¬IsAnchor G (X.entry i))
include hn
theorem detached_short (hu : i ∈ X.pagePending) :
    C.ShortObstacle (X.entry i) ∨
    ∃ e f g k p, C.ThirdGrowth (X.entry i) e f g k ∧ C.fullTriangles g = ∅ ∧
      C.Primary f p k ∧ SinglePartner F (X.entry i) {f,p,k} := by
  obtain ⟨_,_,hind,_,hK,_⟩ := X.pending_facts (X.page_pending_sub hu)
  rcases X.reduce_page h hi hu with H|⟨_,_,_,_,_,A,_,T,hT⟩|⟨e,f,g,r,t,A⟩|
      ⟨_,_,_,_,_,_,_,A,B,_⟩|⟨_,_,_,he,A,_⟩|⟨e,f,g,k,p,A,hg,hb,B,hp⟩
  · exact .inl H
  · exact (not_self_base h hn A.single A.long hT).elim
  · have ho : ∀ p ∈ X.entry i, ∀ a, ¬C.ExteriorOption p a :=
      fun _ hp _ hA => not_self_key h hn A.single hp hA.2
    by_cases he : r = t
    · subst t
      exact (hind (.common A ho)).elim
    by_cases hg : C.fullTriangles g = ∅
    · exact (hind (.empty A hg ho)).elim
    rcases A.different_cases h he (nonempty_iff_ne_empty.mpr hg) with H|H <;>
      exact (not_self_key h hn A.single A.third H).elim
  · exact (not_self_base h hn A.single B.edge B.member).elim
  · obtain ⟨T,hT⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) A.bases)
    rw [he] at hn
    exact (not_self_base h hn A.single (A.arms h).2.1 hT).elim
  right
  refine ⟨e,f,g,k,p,A,hg,B,hp.resolve_left ?_⟩
  intro hsp
  obtain ⟨_,_,_,_,_,J,_⟩ := A.spoke_outside h hg hb B hsp hK
  exact not_self_base h hn A.single J.edge J.member


theorem detached_neighbor (hu : i ∈ X.costlyPages) : AcrossAnchor G (X.entry i) := by
  rcases X.detached_short h hi hn (X.costly_pages_sub hu) with H|⟨_,_,_,_,_,A,hg,B,hp⟩
  · rcases H with ⟨_,_,_,hw|hw⟩|⟨_,_,hw⟩|⟨_,_,_,_,_,_,_,_,_,_,hw⟩ <;>
      exact wait_across h hi (X.entry_single i) hw
  by_contra hh
  apply (mem_filter.mp hu).2
  intro P L
  exact (X.short_basic_local h hi P _ _ A hg
    (eq_empty_of_forall_notMem (fun _ H => not_self_base h hn A.single A.second H))
    B hp (by_contra fun hE => hh (wait_across h hi A.single (X.needs_opposite h hE)))).relax
    le_rfl (by decide) (by norm_num)

variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

theorem detached_payment (hu : i ∈ X.pagePending) :
    X.LocalMarkClaim P K D L i (203/2) := by
  rcases X.detached_short h hi hn hu with H|⟨_,_,_,_,_,A,hg,B,hp⟩
  · rcases H with ⟨_,_,A,_⟩|⟨_,A,_⟩|⟨_,_,_,_,_,_,A,_⟩
    · obtain ⟨_,_,he,Y,hy⟩ := A.rules
      exact X.pair_mark_local K P D L he Y hy
    · exact (X.plain_four K P D L A).mono (by norm_num)
    refine X.pair_mark_local K P D L A.edge A.short ?_
    intro W g k J
    rcases A.paid J with ht|hu|he
    · exact .inr (.inl ht)
    · exact .inr (.inr hu)
    exact .inl he
  exact (X.plain_short h K P D L A hg
    (eq_empty_of_forall_notMem (fun _ H => not_self_base h hn A.single A.second H)) B).mono
      (by norm_num)

end RegularIndex
end ColorPlan
end
end Tuza

