import Tuza.Joint18Source

/-! # The single basic contact determines the extra-bit test in each orientation -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut

theorem RequestPair.only_key (R : C.RequestPair r u w v z)
    (h : IsFeasible (triangles G) F) (hs : (C.basicTriangles s(r,u)).card ≤ 1) :
    ∀ k, C.BasicKey s(r,u) k → k = s(w,u) := by
  have ht := triangle_mem G (R.demand.adj h) R.red.adj (R.swap.demand.adj h).symm
  have hx := C.single_nonbase h R.second (show s(r,w) ∈ tri r w z by simp [tri])
  have hm : tri r u w ∈ C.basicTriangles s(r,u) :=
    C.mem_basicTriangles.mpr ⟨ht,_,hx,_,R.red.out,by rw [book_sides]⟩
  rintro k ⟨ho,f,hf,hf'⟩
  have hi : {s(r,u),f,k} ∈ C.basicTriangles s(r,u) :=
    C.mem_basicTriangles.mpr ⟨hf',_,hf,_,ho,rfl⟩
  have he := card_le_one.mp hs _ hi _ hm
  rw [eq_swap (a := w) (b := u)]
  exact (C.basic_triangle_iff R.first (show s(r,u) ∈ tri r u v by simp [tri])
    hf' ht rfl (by rw [book_sides]) (mem_sdiff.mp hx).1 ho).mpr he

def PairSource.of_rules (R : C.RequestPair r u w v z)
    (h : IsFeasible (triangles G) F) {W Z : Edges V} {e f g k p q : Sym2 V}
    (A : C.PrimeRule (tri r u v) (tri r u w) W e f p)
    (B : C.PrimeRule (tri r w z) (tri r u w) Z g k q)
    (hs : (C.basicTriangles s(r,u)).card ≤ 1)
    (ht : (C.basicTriangles s(r,w)).card ≤ 1) : C.PairSource :=
  ⟨r,u,w,v,z,R,W,Z,A.light,B.light,by
      obtain ⟨_,_,D⟩ := A.payment
      exact ⟨_,D.left,D.right⟩,by
      obtain ⟨_,_,D⟩ := B.payment
      rw [tri_swap_last]
      exact ⟨_,D.left,D.right⟩,R.only_key h hs,R.swap.only_key h ht⟩

end
end Tuza.ColorPlan

