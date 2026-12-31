import Tuza.SpecialCommon
import Tuza.BaseOpening

/-! # A released base contact in the symmetric case of Lemma 7.1 -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F} {P Q U : PageGroup (Sym2 V)}
    {S T : Finset (Sym2 V)} {x y z u v w a b l t q n : V} {r f d k : Sym2 V}

/-- At a symmetric pair, the partner of a basic witness belongs to
a single. No input of a released base can therefore lie in it. -/
theorem BasicTipKey.core_or_external (Y : C.BasicTipKey y z q s(z,q))
    (X : C.BasicTipKey x z q s(z,q))
    (h : IsOptimal (triangles G) F) (hs : {tri x y z} ∈ F)
    (hb : ∃ k, C.BaseKey s(x,z) k) :
    ∀ e ∈ tri y z q, e ∈ core (F \ C.B) ∨ e ∉ extended G F := by
  obtain ⟨k,hk⟩ := hb
  have hne : s(z,q) ≠ k := fun he => C.basic_not_base h hs (tip_edge _ _ _) X.basic (he.symm ▸ hk)
  have he : s(y,z) ∈ tri x y z := by simp [tri]
  have ht := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have hn : s(x,z) ≠ s(y,z) := by simp only [Ne,Sym2.eq_iff]; grind only
  obtain ⟨f,hf,hu⟩ := Y.openTip.edge
  obtain ⟨W,hw,_,hfw⟩ := C.base_loose_single h hs (tip_edge _ _ _) he hn hk hf
    (a := s(z,q)) (.inl ⟨Y.2.1,rfl⟩) (hu ▸ Y.1) hne
  intro e hm
  rw [hu,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact .inl (mem_biUnion.mpr ⟨_,C.single_ordinary hs,by simpa using he⟩)
  · exact .inl (mem_biUnion.mpr ⟨_,C.single_ordinary hw,by simpa using hfw⟩)
  exact .inr Y.2.1

theorem HasBaseTip.other_single (X : C.HasBaseTip x z n)
    (h : IsFeasible (triangles G) F) (hs : {S} ∈ F) (hn : s(x,z) ∉ S) :
    Disjoint (tri x z n) S := by
  obtain ⟨_,_,_,_,⟨i,hi,hfi,_⟩,hr,he⟩ := X
  have hbook := C.ordinary hi
  rw [he,disjoint_insert_left,disjoint_insert_left,disjoint_singleton_left]
  exact ⟨hn,fun hf => (mem_sdiff.mp (C.single_nonbase h hs hf)).2
    (mem_biUnion.mpr ⟨i,hbook,hfi⟩),
    fun hm => C.red_out h hr (IsFeasible.single_sub (C.single_ordinary hs) hm)⟩

theorem BaseOpening.different (X : BaseOpening G H U T f d)
    (h : IsFeasible (triangles G) H) (hp : P ∈ books H)
    (hc : r ∈ closings G P) (hr : r ∈ core H) : U ≠ P := by
  rintro rfl
  obtain ⟨hi,hic⟩ := mem_filter.mp hp
  have heq := card_le_one.mp ((h.valid _ hi).closings_card hic) _ X.closing _ hc
  exact X.off (heq.symm ▸ hr)

theorem BaseOpening.release_after (X : BaseOpening G H U T f d)
    (ha : IsFeasible (triangles G) A) (hu : U ∈ A) (hsub : occupied A ⊆ occupied H)
    (hcore : core A ⊆ core H) (hf : f ∉ occupied A) :
    ∃ B, IsFeasible (triangles G) B ∧ score A ≤ score B + 1 ∧
      occupied B ⊆ insert d (occupied A) ∧ bases B ⊆ insert d (bases A) ∧
      Disjoint T (occupied B) := by
  have hav := ha.avoid_noncore (show d ∉ core A from fun hm => X.off (hcore hm))
  obtain ⟨B,hb,ho,hdis,hbs,hc,_⟩ := ha.turn_batch
    (mem_filter.mpr ⟨hu,(mem_filter.mp X.book).2⟩) X.closing (X := ∅)
    (by simp) (by simp) (fun i hi => hav i (mem_sdiff.mp hi).1)
  simp only [card_empty,Nat.add_zero,union_empty] at hc hdis
  refine ⟨B,hb,hc,ho,hbs,disjoint_left.mpr ?_⟩
  intro e he heo
  have hm := (mem_insert.mp (ho heo)).resolve_left (fun heq => X.away (heq ▸ he))
  exact (X.old _ he (hsub hm)).elim (fun heq => hf (heq ▸ hm))
    (disjoint_left.mp hdis heo)

private theorem keep_paid {B : GroupFamily (Sym2 V)}
    (h : Disjoint T (occupied A) ∨ HasPartner A T)
    (hd : d ∉ T) (hb : IsFeasible (triangles G) B)
    (ho : occupied B ⊆ insert d (occupied A)) (hbs : bases B ⊆ insert d (bases A)) :
    Disjoint T (occupied B) ∨ HasPartner B T := by
  rcases h with h|h
  · exact .inl (Disjoint.mono_right ho (disjoint_insert_right.mpr ⟨hd,h⟩))
  exact h.restrict_away hd hb ho hbs

namespace Twin
variable (D : C.Twin P Q u v w x y z a b z)
include D

/-- One released base, two basic contacts and the original test
triangle give a strict gain after turning both special books. -/
theorem use_base (h : IsOptimal (triangles G) F)
    (X : C.HasBaseTip x z n) (Y : C.BasicTipKey y z q s(z,q))
    (Z : C.BasicTipKey a z t s(z,t))
    (hy : ∀ e ∈ tri y z q, e ∈ core (F \ C.B) ∨ e ∉ extended G F)
    (hz : ∀ e ∈ tri a z t, e ∈ core (F \ C.B) ∨ e ∉ extended G F)
    (hxy : Disjoint (tri x z n) (tri y z q)) (hxz : Disjoint (tri x z n) (tri a z t))
    (hqt : q ≠ t) : False := by
  have y' : C.Pick u w x y z y q s(z,q) := ⟨.inr rfl,Y.openTip,
    fun he => False.elim ((D.right.toClosingSite.base_outside h.feasible).2.2 he.symm)⟩
  have z' : C.Pick w u a b z a t s(z,t) := ⟨.inl rfl,Z.openTip,
    fun he => False.elim ((D.left.toClosingSite.base_outside h.feasible).2.2 he.symm)⟩
  obtain ⟨H,U,d,ho,hsub,hback,hd,O⟩ := X.opening h D.left.single (tip_edge _ _ _)
  obtain ⟨A,M⟩ := D.rotate h.feasible ho.feasible hsub hback
  have liftBook {i} (hi : i ∈ books (F \ C.B)) : i ∈ books H :=
    mem_filter.mpr ⟨hsub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have hca : s(x,y) ∈ core H := mem_biUnion.mpr ⟨_,hsub (C.single_ordinary D.left.single),
    by simp [tri]⟩
  have hcb : s(a,b) ∈ core H := mem_biUnion.mpr ⟨_,hsub (C.single_ordinary D.right.single),
    by simp [tri]⟩
  have hup := O.different ho.feasible (liftBook D.left.book) D.left.closing hca
  have huq := O.different ho.feasible (liftBook D.right.book) D.right.closing hcb
  obtain ⟨B,hB,hcost,hbo,hbs,hbf⟩ := O.release_after M.feasible
    (M.keeps U O.book hup huq) M.support M.core_sub (M.left _ (.inl rfl))
  have hdt : d ∉ tri u v w := by
    rw [book_sides,mem_insert,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact O.off (mem_biUnion.mpr ⟨_,hsub (mem_filter.mp D.left.book).1,D.left.base⟩)
    · exact D.left.exterior hd
    · exact O.off (mem_biUnion.mpr ⟨_,hsub (mem_filter.mp D.right.book).1,
        by rw [Sym2.eq_swap]; exact D.right.base⟩)
  have hfree : Disjoint (tri u v w) (occupied B) :=
    Disjoint.mono_right hbo (disjoint_insert_right.mpr ⟨hdt,M.free⟩)
  have hdout (e) (hm : e ∈ core (F \ C.B) ∨ e ∉ extended G F) : e ≠ d := by
    rintro rfl
    rcases hm with hm|hm
    · obtain ⟨i,hi,hei⟩ := mem_biUnion.mp hm
      exact O.off (mem_biUnion.mpr ⟨i,hsub hi,hei⟩)
    exact hm hd
  have hdy : d ∉ tri y z q := fun hm => hdout _ (hy _ hm) rfl
  have hdz : d ∉ tri a z t := fun hm => hdout _ (hz _ hm) rfl
  have hy' := D.paid h ho.feasible hsub M y' (fun hm => Y.2.1 (hback hm))
  have hz' := D.flip.paid h ho.feasible hsub M.flip z' (fun hm => Z.2.1 (hback hm))
  have hwz := (D.right.toClosingSite.base_outside h.feasible).2.2
  have htx : Disjoint (tri u v w) (tri x z n) :=
    D.left.disjoint h.feasible (.inl rfl) (fun he => False.elim (hwz he.symm))
  have hty := D.misses h.feasible y'
  have htz := D.flip.misses h.feasible z'
  rw [tri_rotate w v u,tri_swap v u w] at htz
  have hyz := D.common_disjoint h (.inr rfl) (.inl rfl) Y.openTip Z.openTip hqt
  have hp := ((empty_packing _).insert X.1 (by simp)).insert D.left.triangle (by simpa using htx)
  have hq := ((empty_packing _).insert Z.1 (by simp)).insert Y.1 (by simpa using hyz)
  have hnt : tri u v w ≠ tri x z n := fun heq =>
    disjoint_left.mp htx (tip_edge _ _ _) (heq ▸ tip_edge _ _ _)
  have hny : tri y z q ≠ tri a z t := fun heq =>
    disjoint_left.mp hyz (tip_edge _ _ _) (heq ▸ tip_edge _ _ _)
  refine ho.gain_after_change (triangles_triple G) hB hp hq ?_ ?_ ?_ ?_ (.inr ?_)
  · simp [hty,htz,hxy,hxz]
  · simp [hfree,hbf]
  · intro T hT
    simp only [mem_insert,notMem_empty,or_false] at hT
    rcases hT with rfl|rfl
    · exact keep_paid hy' hdy hB hbo hbs
    exact keep_paid hz' hdz hB hbo hbs
  · simp [hnt,hny]; have := M.score_eq; omega
  · simp [hnt,hny]; have := M.score_eq; omega

end Twin
end Tuza.ColorPlan
