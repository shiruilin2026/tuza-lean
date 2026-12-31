import Tuza.ScarceAligned
import Tuza.WeakSort

/-! # The few-mark case is exactly what remains after reserve strong singles -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


theorem FreeReserve.inputless {i : C.B} (H : C.FreeReserve g i)
    (hf : IsFeasible (triangles G) F) : C.InputlessBlock i.val := by
  intro d hd f hc
  have hs : d ∈ supplement G (F \ C.B) := by
    refine mem_sdiff.mpr ⟨?_,C.calls_free hf hc⟩
    obtain ⟨j,hj,_,he⟩ := hc
    exact mem_biUnion.mpr ⟨j,C.ordinary hj,he⟩
  have ht : d ∈ blockSet G i.val := by
    obtain ⟨hi,hc⟩ := mem_filter.mp (C.sub i.property)
    rw [(hf.valid _ hi).blockSet_eq hc (C.closes _ i.property).1]
    rwa [zone,ite_eq_left i.property] at hd
  exact notMem_empty _ (H.2 ▸ (show d ∈ blockInputs G (F \ C.B) i.val from mem_inter.mpr ⟨hs,ht⟩))

theorem MarkBase.as_contact (B : C.MarkBase g r) :
    ∃ a d k, C.Calls a d ∧ C.Tag r k ∧ r ∈ extended G F ∧ {g,a,r} ∈ triangles G := by
  obtain ⟨hr,a,ha,hb,ht⟩ := B
  obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hb
  obtain ⟨j,hj,hrj⟩ := C.inBlock r hr
  have H := C.released_base hi ha hfi
  obtain ⟨d,hd,_⟩ := C.input i H
  exact ⟨a,d,_,⟨i,H,hfi,hd⟩,.inr ⟨j,hj,rfl,hrj⟩,C.block_subset_extended hj hrj,ht⟩

include h in
theorem Scarce.few_marks (A : C.Scarce S f g m) (hn : ¬C.UnusedChoice m)
    (hl : 3 ≤ C.basicSize f) (hg : (C.exteriorBases g).card = 1)
    (hc : (C.baseTriangles g).card ≤ 2) : C.FewMarks g := by
  constructor
  · intro r s H J
    obtain ⟨a,d,k,ha,hk,hr,ht⟩ := H.as_contact
    obtain ⟨b,e,l,hb,hl,hs,hu⟩ := J.as_contact
    have hr' : C.Red r := .inr H.1
    have hs' : C.Red s := .inr J.1
    have hrk : k ∈ extended G F := by
      by_contra hn
      exact hn (C.exterior_tag hk hn ▸ hr)
    have hsl : l ∈ extended G F := by
      by_contra hn
      exact hn (C.exterior_tag hl hn ▸ hs)
    rw [← card_exteriorOptions A.single A.second] at hg
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (C.exteriorOptions g).card by omega)
    obtain ⟨hz,hk'⟩ := mem_exteriorOptions.mp hz
    have heq : k = l := by
      by_contra hne
      have hu' : Three (C.BaseKey g) :=
        ⟨k,l,z,⟨_,_,_,ha,hk,hr',ht⟩,⟨_,_,_,hb,hl,hs',hu⟩,hk',hne,
          ne_of_mem_of_not_mem hrk hz,ne_of_mem_of_not_mem hsl hz⟩
      have := (C.three_base_iff h A.single A.second).mp hu'
      omega
    have hh := (C.base_triangle_iff h A.single A.second ht hu rfl rfl ha hb hr' hs' hk hl).mp heq
    have hm : r ∈ ({g,b,s} : Finset _) := by rw [← hh]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    have hn := C.red_out h.feasible hr'
    have hg' := IsFeasible.single_sub (C.single_ordinary A.single) A.second
    have hf := (mem_sdiff.mp (hb.blue h.feasible)).1
    grind only
  intro i j H J
  by_contra hij
  have hs := (h.feasible.valid _ A.single).subset (mem_singleton_self _)
  obtain ⟨x,y,z,hg',hf',hS⟩ := triangle_common_order hs A.second A.first A.fg.symm
  subst S g f
  have hm := A.last
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hm
  obtain rfl := (hm.resolve_left A.gm.symm).resolve_left A.fm.symm
  have ha : C.ReserveLengths y z x := by
    rw [eq_swap (a := x) (b := y)] at hg hc H J
    rw [eq_swap (a := x) (b := z)] at hl
    refine ⟨A.swap.empty,by rw [eq_swap]; exact A.empty,hl,hg,hc,_,_,
      ⟨H.1,H.inputless h.feasible⟩,⟨J.1,J.inputless h.feasible⟩,fun he => hij (Subtype.ext he)⟩
  exact hn ⟨y,z,x,rfl,by rw [← tri_rotate]; exact A.single,.inr (.inr ha)⟩

theorem Scarce.one_exterior (A : C.Scarce S f g m) (hf : IsFeasible (triangles G) F)
    (hg : (C.exteriorOptions g).card = 1) :
    ∃ x y z, g = s(x,y) ∧ C.OneExterior x y z ∧
      ∀ a ∈ C.blue, ∀ r ∉ extended G F, {s(x,y),a,r} ∈ triangles G → r = s(x,z) := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (C.exteriorOptions g).card by omega)
  obtain ⟨a,d,hc,ht⟩ := (mem_exteriorOptions.mp hp).triangle
  have hr := (mem_exteriorOptions.mp hp).1
  obtain ⟨y,x,z,rfl,rfl,rfl,htri⟩ := named_contact ht rfl
  refine ⟨x,y,z,eq_swap,⟨by rw [tri_swap,← htri]; exact ht,?_,hc.blue hf,hr⟩,?_⟩
  · rw [eq_swap]
    exact C.single_edge_blue hf A.single A.second
  intro b hb r hr hu
  rw [eq_swap (a := x) (b := y)] at hu
  have hq := (blue_contact_outer hb hr hu).resolve_left (A.blank _ A.second A.fg.symm _)
  exact card_le_one.mp hg.le _ (mem_exteriorOptions.mpr hq) _ hp

include h in
theorem OrderedLists.scarce {x y z : V} (D : C.OrderedLists x y z)
    (hl : C.basicSize s(x,y) = 0) : C.Scarce (tri x y z) s(y,z) s(x,y) s(x,z) := by
  have hm := card_eq_zero.mp (show C.basicSize s(x,z) = 0 from Nat.eq_zero_of_le_zero
    (D.short.trans hl.le))
  have hd := tri_distinct ((h.feasible.valid _ D.single).subset (mem_singleton_self _))
  refine Scarce.of_sizes D.single (by simp [tri]) (by simp [tri]) (tip_edge _ _ _)
    ?_ ?_ ?_ (card_eq_zero.mp hl) hm h.feasible <;> rw [ne_eq,Sym2.eq_iff] <;> grind only


end
end Tuza.ColorPlan

