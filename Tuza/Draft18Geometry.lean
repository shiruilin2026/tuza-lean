import Tuza.Draft18Sources
import Tuza.ThirdLists
import Tuza.UnsharedUniform

/-! # Reading the two short-payment cases from the manuscript's lists -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {u v x z : V} {p d l t f : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

include h hi in
theorem ThirdSpoke.full18 (B : C.ThirdSpoke u v x z d)
    (H : C.SideBase (tri u v x) s(u,v) s(v,x) p l t)
    (ho : t ∉ extended G F) :
    ∃ P Y y, C.Short18 (tri u v x) s(u,v) P Y y (205/4) := by
  apply B.source18 h H ho
  obtain ⟨hm,hg,_⟩ := B.lengths.shared_lists h hi B.third H
  intro e he hf T ht
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  rcases he.resolve_left hf with rfl|rfl
  · rw [hm,mem_singleton] at ht
    exact .inr (.inl ht)
  by_cases hb : T ∈ C.basicTriangles s(v,x)
  · obtain ⟨hT,w,hw,r,hr,rfl⟩ := C.mem_basicTriangles.mp hb
    obtain rfl := B.lengths.unique _ ⟨hr,w,hw,hT⟩
    exact .inl (contact_of_same_red hT (B.spoke18 h).1 rfl rfl)
  have hn := mem_sdiff.mpr ⟨ht,hb⟩
  rw [hg,mem_singleton] at hn
  exact .inr (.inr hn)

namespace RegularIndex
variable {X : C.RegularIndex} {i : Fin (singleCount F)}

include h in
theorem GiantLong.short18 (H : X.GiantLong i f) :
    ∃ P Y y, C.Short18 (X.entry i) f P Y y (73/2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,A,J,ho,hp,hl⟩ := H
  exact A.short18 h J ho hp hl

end RegularIndex
end
end Tuza.ColorPlan
