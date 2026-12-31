import Tuza.AnchorLocal

/-! # Page estimates away from the anchoring triangles of books -/
namespace Tuza
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T U : Edges V}
    {e f d r : Sym2 V} {g : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

/-- An anchored book whose anchoring triangle is the specified `S`. -/
def AnchoredAt (G : SimpleGraph V) (S : Finset (Sym2 V)) (f d : Sym2 V) : Prop :=
  ∃ g, ValidGroup (triangles G) g ∧ g.card = 2 ∧ f ∈ fixedEdges g ∧ d ∈ closings G g ∧
    ∃ T ∈ triangles G, f ∈ T ∧ ¬ T ⊆ insert d (support g) ∧
    ∃ U ∈ triangles G, d ∈ U ∧ Disjoint U (support g) ∧
    S ∈ triangles G ∧ Disjoint S (support g) ∧ d ∉ S ∧ Disjoint U S ∧
    ∃ e ∈ S, e ∈ T ∧ e ≠ f ∧ e ≠ d

theorem anchoredAt_book (h : AnchoredAt G S f d) : AnchoredBook G f d := by
  obtain ⟨g,hg,hc,hf,hd,T,ht,hft,hnt,U,hu,hdu,hug,hS⟩ := h
  exact ⟨g,hg,hc,hf,hd,T,ht,hft,hnt,U,hu,hdu,hug,S,hS⟩

/-- A triangle is near an anchor when it is the anchor or meets a
triangle that also meets the anchor. All intersections are in edges. -/
def NearAnchor (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  ∃ R f d, AnchoredAt G R f d ∧
    (R = S ∨ ∃ T ∈ triangles G, ¬Disjoint S T ∧ ¬Disjoint R T)

namespace ColorPlan
include h

theorem Calls.anchored_at (A : C.Calls f d) (hs : {S} ∈ F) (he : e ∈ S)
    (ht : T ∈ triangles G) (het : e ∈ T) (hft : f ∈ T) : AnchoredAt G S f d := by
  have hds : d ∉ S := fun hh =>
    C.calls_free h.feasible A (mem_biUnion.mpr ⟨_,C.single_ordinary hs,by simpa using hh⟩)
  obtain ⟨g,hg,hf,hd⟩ := A
  obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary hg)
  have hgF := (mem_sdiff.mp ho).1
  have hsg : Disjoint S (support g) := by
    have hne : {S} ≠ g := by rintro rfl; simp at hc
    simpa only [Function.onFun,support_singleton] using h.feasible.disjoint hs hgF hne
  have heg := disjoint_left.mp hsg he
  have hed : e ≠ d := fun h => hds (h ▸ he)
  have hef : e ≠ f := fun h => heg (h.symm ▸ fixed_subset _ hf)
  obtain ⟨U,hu,hdu,hug,hus⟩ := anchored_target_face h hs hds hg hd
  refine ⟨g,h.feasible.valid _ hgF,hc,hf,hd,T,ht,hft,?_,U,hu,hdu,hug,
    (h.feasible.valid _ hs).subset (mem_singleton_self _),hsg,hds,hus,e,he,het,hef,hed⟩
  exact fun H => (mem_insert.mp (H het)).elim hed heg

variable {i : Fin (singleCount F)} {k : Sym2 V}

theorem far_anchor_key (hn : ¬NearAnchor G S) (hs : {S} ∈ F)
    (he : e ∈ S) (H : C.BaseKey e k) : False := by
  obtain ⟨f,d,r,J,_,_,ht⟩ := H
  exact hn ⟨S,f,d,J.anchored_at h hs he ht (by simp) (by simp),.inl rfl⟩

theorem far_anchor_base (hn : ¬NearAnchor G S) (hs : {S} ∈ F)
    (he : e ∈ S) (ht : T ∈ C.baseTriangles e) : False := by
  obtain ⟨ht,f,d,r,J,_,rfl⟩ := C.mem_baseTriangles.mp ht
  exact hn ⟨S,f,d,J.anchored_at h hs he ht (by simp) (by simp),.inl rfl⟩

include hi
theorem disp_anchored_at (hs : {S} ∈ F) (hd : C.Dispensable S T) :
    ∃ f d, AnchoredAt G S f d := by
  obtain ⟨_,P,R,hP,_⟩ := hd
  obtain ⟨o,_,hc,f,q,d,H⟩ := (C.structured h hi).2 _ hs P R hP
  obtain ⟨u,hu⟩ := card_pos.mp (hc.symm ▸ Nat.zero_lt_two :
    0 < ((univ : Finset S).erase o).card)
  have ha := H.calls u (mem_erase.mp hu).1
  exact ⟨_,_,ha.anchored_at h H.single u.property (hP.2 u).1
    (by rw [H.eq]; simp) (by rw [H.eq]; simp)⟩

/-- The opposite single carries the anchor. The waiting contact joins
it to the single whose local estimate is being computed. -/
theorem far_anchor_wait (hn : ¬NearAnchor G S) (hw : C.WaitsForTail S T) : False := by
  obtain ⟨U,hu,_,e,f,k,I,_,J,hd⟩ := hw
  obtain ⟨p,d,hA⟩ := disp_anchored_at h hi hu hd
  exact hn ⟨U,p,d,hA,.inr ⟨T,I.1,not_disjoint_iff.mpr ⟨e,I.2.2.1,I.demand_mem⟩,
    not_disjoint_iff.mpr ⟨f,J.2.2.1,J.demand_mem⟩⟩⟩

theorem far_anchor_obstacle (hn : ¬NearAnchor G S) (H : C.ShortObstacle S) : False := by
  rcases H with ⟨_,_,_,hw|hw⟩|⟨_,_,hw⟩|⟨_,_,_,_,_,_,_,_,_,_,hw⟩ <;>
    exact far_anchor_wait h hi hn hw

namespace RegularIndex
variable (X : C.RegularIndex) (hn : ¬NearAnchor G (X.entry i))
include hn

theorem far_anchor_short (hu : i ∈ X.pagePending) :
    ∃ e f g k p, C.ThirdGrowth (X.entry i) e f g k ∧ C.fullTriangles g = ∅ ∧
      C.Primary f p k ∧ SinglePartner F (X.entry i) {f,p,k} := by
  obtain ⟨_,_,hind,_,hK,_⟩ := X.pending_facts (X.page_pending_sub hu)
  rcases X.reduce_page h hi hu with H|⟨_,_,_,_,_,A,_,T,hT⟩|⟨e,f,g,r,t,A⟩|
      ⟨_,_,_,_,_,_,_,A,B,_⟩|⟨_,_,_,he,A,_⟩|⟨e,f,g,k,p,A,hg,hb,B,hp⟩
  · exact (far_anchor_obstacle h hi hn H).elim
  · exact (far_anchor_base h hn A.single A.long hT).elim
  · have ho : ∀ p ∈ X.entry i, ∀ a, ¬C.ExteriorOption p a :=
      fun _ hp _ hA => far_anchor_key h hn A.single hp hA.2
    by_cases he : r = t
    · subst t
      exact (hind (.common A ho)).elim
    by_cases hg : C.fullTriangles g = ∅
    · exact (hind (.empty A hg ho)).elim
    rcases A.different_cases h he (nonempty_iff_ne_empty.mpr hg) with H|H <;>
      exact (far_anchor_key h hn A.single A.third H).elim
  · exact (far_anchor_base h hn A.single B.edge B.member).elim
  · obtain ⟨T,hT⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) A.bases)
    rw [he] at hn
    exact (far_anchor_base h hn A.single (A.arms h).2.1 hT).elim
  refine ⟨e,f,g,k,p,A,hg,B,hp.resolve_left ?_⟩
  intro hsp
  obtain ⟨_,_,_,_,_,J,_⟩ := A.spoke_outside h hg hb B hsp hK
  exact far_anchor_base h hn A.single J.edge J.member

variable (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

theorem far_anchor_local (hu : i ∈ X.pagePending) :
    X.LocalPageBill P D L i 76 6 1 := by
  obtain ⟨_,_,_,_,_,A,hg,B,hp⟩ := X.far_anchor_short h hi hn hu
  exact X.short_basic_local h hi P D L A hg
    (eq_empty_of_forall_notMem (fun _ H => far_anchor_base h hn A.single A.second H))
    B hp (by_contra fun hE => far_anchor_wait h hi hn (X.needs_opposite h hE))

end RegularIndex
end ColorPlan
end
end Tuza
