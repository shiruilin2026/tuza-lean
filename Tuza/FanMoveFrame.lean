import Tuza.FanMove

/-! # A triangle through a reconfigured base forces a compulsory base -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P Q : PageGroup (Sym2 V)} {S T : Finset (Sym2 V)}
    {a x y u v w z : V} {e f r g : Sym2 V}

namespace ColorPlan
variable (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

theorem selected_special {I : PageGroup (Sym2 V)} {m : Sym2 V}
    (hf : IsFeasible (triangles G) F) (hp : I ∈ C.chooseAll.selected)
    (hs : {S} ∈ F) (hm : m ∈ S) (hc : m ∈ closings G I) : S ∈ C.specialSingles := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact (C.chooseAll.allowed i).owner hf hs hm hc ▸ i.property

namespace FanMove
variable (M : C.FanMove S P s(u,v) r)
include M

theorem as_frame (ht : tri u v w ∈ triangles G) (he : s(u,w) ∉ extended G F) :
    ∃ x y a, S = tri x y a ∧ C.SpecialFrame P u v w x y a := by
  obtain ⟨x,y,a,eq,hc,_⟩ := M.position
  exact ⟨x,y,a,eq,⟨⟨eq ▸ M.single,M.book,M.turn.old,hc⟩,ht,he⟩⟩

include h hi
theorem other_oriented (ht : tri u v w ∈ triangles G) (he : s(u,w) ∉ extended G F)
    (hr : r ∉ tri u v w) : s(v,w) ∈ C.compulsory \ bases C.chooseAll.selected := by
  obtain ⟨x,y,a,eq,J⟩ := M.as_frame ht he
  refine mem_sdiff.mpr ⟨J.switch_compulsory h M.toSwitch hr,?_⟩
  intro hv
  have ht' : tri w v u ∈ triangles G := by rw [tri_rotate,tri_swap]; exact ht
  obtain ⟨Q,hq,b,c,d,H,R⟩ := (C.chooseAll.specialBooks h hi).frame ht'
    (by rw [Sym2.eq_swap]; exact hv) (by rw [Sym2.eq_swap]; exact he)
  have hn : tri b c d ≠ tri x y a := by
    intro heq
    exact M.separate ((heq.trans eq.symm) ▸
      selected_special h.feasible hq H.single (by simp [tri]) H.closing)
  have D : C.Twin Q P w v u b c d x y a := ⟨H,J,hn⟩
  have K : C.Switch (tri x y a) P s(u,v) r := eq ▸ M.toSwitch
  exact D.with_switch h K R (by rw [tri_rotate,tri_swap]; exact hr)

omit M in
theorem other (A : C.FanMove S P e r) (ht : T ∈ triangles G) (he : e ∈ T)
    (hf : f ∈ T) (hext : f ∉ extended G F) (hr : r ∉ T) :
    ∃ g ∈ C.compulsory \ bases C.chooseAll.selected, T = {e,f,g} := by
  have hne : e ≠ f := fun eq => hext (eq ▸ mem_union_left _ (in_old_support A.old))
  obtain ⟨u,v,w,rfl,rfl,rfl⟩ := triangle_common_order ht he hf hne
  exact ⟨_,A.other_oriented h hi ht hext hr,book_sides _ _ _⟩

end FanMove
end ColorPlan
end Tuza
