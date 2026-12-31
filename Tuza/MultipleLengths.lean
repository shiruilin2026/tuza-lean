import Tuza.MultipleHigh
import Tuza.OpposingBound
import Tuza.PairedCases

/-! # Contact counts at weak singles with several additions (§16) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

structure MultipleLengths (C : ColorPlan G F) (u v x : V) : Prop where
  single : {tri u v x} ∈ F
  gap : C.basicTriangles s(u,v) = ∅
  short : (C.basicTriangles s(u,x)).card = 1
  long : 2 ≤ (C.basicTriangles s(v,x)).card
  bases : 2 ≤ (C.baseTriangles s(u,x)).card
  weak : ¬ C.StrongLengths u v x

namespace MultipleLengths
variable (A : C.MultipleLengths u v x)
include A

theorem no_mark : ¬ ∃ i, C.MarkedReserve s(u,x) i :=
  fun hh => A.weak (.inl ⟨A.long,.inr ⟨A.short,hh⟩⟩)

theorem two : (C.basicTriangles s(v,x)).card = 2 := by
  by_contra hh
  exact A.weak (.inr (.inl ⟨A.gap,A.short,A.long,A.no_mark,A.bases,fun h₂ => (hh h₂).elim⟩))

theorem few (hc : 3 ≤ (C.baseTriangles s(u,x)).card) :
    (C.basicTips u x ∪ C.basicTips v x).card = 2 ∧
      (C.fullTriangles s(v,x)).card ≤ 3 := by
  by_contra! hh
  exact A.weak (.inr (.inl ⟨A.gap,A.short,A.long,A.no_mark,A.bases,
    fun _ => ⟨hc,fun hu => by have := hh hu; omega⟩⟩))

include h
theorem shared (hc : 3 ≤ (C.baseTriangles s(u,x)).card) :
    ∃ c, C.BasicKey s(u,x) s(x,c) ∧ C.BasicKey s(v,x) s(x,c) := by
  have H := (A.few hc).1
  have hu : (C.basicTips v x).card = 2 := by rw [C.card_basicTips,A.two]
  have heq := eq_of_subset_of_card_le
    (show C.basicTips v x ⊆ C.basicTips u x ∪ C.basicTips v x from subset_union_right)
    (by omega)
  obtain ⟨c,hs⟩ := C.basic_tips_fixed A.short
  have h₁ := (hs c).mpr rfl
  have h₂ : C.HasBasicTip v x c := by
    rw [← C.mem_basicTips,heq]
    exact mem_union_left _ (C.mem_basicTips.mpr h₁)
  have hs' : {tri x u v} ∈ F := by rw [tri_rotate]; exact A.single
  have hm : tri x u c ∈ C.basicTriangles s(x,u) := by
    rw [tri_swap,eq_swap]
    exact C.basic_tip_triangle.mp (C.mem_basicTips.mpr h₁)
  have hm' : tri x v c ∈ C.basicTriangles s(x,v) := by
    rw [tri_swap,eq_swap]
    exact C.basic_tip_triangle.mp (C.mem_basicTips.mpr h₂)
  have hr := C.fan_basic_keys h hs' (C.mem_basicTips.mp (C.basic_tip_triangle.mpr hm))
    (C.mem_basicTips.mp (C.basic_tip_triangle.mpr hm'))
  exact ⟨c,by rwa [eq_swap (a := u) (b := x),eq_swap (a := v) (b := x)]⟩

theorem arms : s(v,x) ∈ tri u v x ∧ s(u,x) ∈ tri u v x ∧ s(u,x) ≠ s(v,x) := by
  have hd := tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  exact ⟨by simp [tri],tip_edge ..,by rw [ne_eq,Sym2.eq_iff]; grind only⟩

theorem partners (ht : T ∈ C.basicTriangles s(v,x)) :
    SinglePartner F (tri u v x) T := by
  obtain ⟨hf,he,hef⟩ := A.arms h
  obtain ⟨ht,g,hg,t,hout,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨_,hk,hn⟩ := (C.two_base h A.single he A.bases).avoid t
  obtain ⟨P,hP,hne,hgp⟩ := C.base_loose_single h A.single he hf hef hk hg
    (a := t) (.inl ⟨hout,rfl⟩) ht hn.symm
  exact ⟨P,hP,hne,not_disjoint_iff.mpr ⟨_,by simp,hgp⟩⟩

include hinj

theorem no_base (hc : 3 ≤ (C.baseTriangles s(u,x)).card) : C.baseTriangles s(v,x) = ∅ := by
  obtain ⟨hf,he,hef⟩ := A.arms h
  by_contra hn
  exact C.three_base_exclusion h hinj A.single he hf hef ((C.three_base_iff h A.single he).mpr hc)
    (base_triangles_nonempty (nonempty_iff_ne_empty.mpr hn))

theorem shared_options : C.exteriorOptions s(v,x) ⊆ C.exteriorOptions s(u,x) := by
  obtain ⟨hf,he,hef⟩ := A.arms h
  obtain ⟨i,j,hi,hj,hne⟩ := C.two_base h A.single he A.bases
  intro r hr
  rw [mem_exteriorOptions] at hr ⊢
  rcases C.base_pair_limit h hinj A.single hf he hef.symm hr.2 hi hj hne with rfl|rfl
  · exact ⟨hr.1,hi⟩
  exact ⟨hr.1,hj⟩

theorem counts :
    (C.exteriorBases s(v,x)).card ≤ (C.exteriorBases s(u,x)).card ∧
    (C.exteriorBases s(u,x)).card ≤ (C.baseTriangles s(u,x)).card := by
  obtain ⟨hf,he,_⟩ := A.arms h
  refine ⟨?_,card_le_card (filter_subset ..)⟩
  rw [← card_exteriorOptions A.single hf,← card_exteriorOptions A.single he]
  exact card_le_card (A.shared_options h hinj)

end MultipleLengths
end Tuza.ColorPlan
