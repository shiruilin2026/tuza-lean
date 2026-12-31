import Tuza.MarkedBookInput

/-! # Applying Lemma 8.1 to regular singles described by the length tests -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z d : V} {i j : PageGroup (Sym2 V)}
    {T U : Finset (Sym2 V)} {e r : Sym2 V}

theorem spokeType_cases (C : ColorPlan G F) (x y z : V) :
    C.spokeType x y z = 0 ∨ C.spokeType x y z = 1 ∨ C.spokeType x y z = 2 := by
  classical
  unfold spokeType
  split <;> split <;> omega

theorem StrongLengths.book_rows (A : C.StrongLengths x y z) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (hs : {tri x y z} ∈ F) (R : C.OrdinaryChoice x y d i j) :
    C.BookRows x y z d i j := by
  have hl := A.bounds
  rw [Sym2.eq_swap (a := x) (b := y)] at hl
  have hr := C.regular_of_strong h hinj (by rwa [tri_swap] : {tri y x z} ∈ F) R.swap hl
  exact (hr.book_rows h R.swap).swap

theorem Regular.rows (A : C.Regular (tri x y z) s(x, y) T) (h : IsOptimal (triangles G) F) :
    ∃ d i j, T = tri x y d ∧ C.BookRows x y z d i j := by
  obtain ⟨a,b,d,i,j,heq,ht,R⟩ := A.choice
  rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,_,ht,A.book_rows h R⟩
  · exact ⟨_,_,_,ht.trans (tri_swap _ _ _),A.book_rows h R.swap⟩

theorem SpokeContact.of_mark (A : C.SpokeContact e T)
    (h : IsFeasible (triangles G) F) (ho : e ∈ occupied (F \ C.B))
    (hm : (T ∩ C.marks).Nonempty) : C.MarkedSpoke e T := by
  obtain ⟨r,hr⟩ := hm
  obtain ⟨hr,hmark⟩ := mem_inter.mp hr
  obtain ⟨ht,f,s,hf,_,rfl⟩ := A
  have hn := C.red_out h (r := r) (.inr hmark)
  rw [mem_insert,mem_insert,mem_singleton] at hr
  have heq := (hr.resolve_left (ne_of_mem_of_not_mem ho hn).symm).resolve_left
    (ne_of_mem_of_not_mem (mem_sdiff.mp hf.nonbase).1 hn).symm
  exact ⟨ht,_,_,hf,heq ▸ hmark,rfl⟩

/-- In the situation of the unnumbered corollary the contacts must be
spoke contacts. No exclusion of base contacts is assumed. -/
theorem BookRows.marked_books (L : C.BookRows x y z d i j) (h : IsOptimal (triangles G) F)
    (A : C.BookContact s(x, z) T) (B : C.BookContact s(x, z) U)
    (ht : (T ∩ C.marks).Nonempty) (hu : (U ∩ C.marks).Nonempty) (hne : T ≠ U) :
    C.MarkedSpoke s(x, z) T ∧ C.MarkedSpoke s(x, z) U := by
  have hn : ¬ C.AtMostOneBook x y z := fun he => hne (he T U (.inl A) (.inl B))
  have ho := IsFeasible.single_sub (C.single_ordinary L.single) (tip_edge _ _ _)
  exact ⟨(A.resolve_left (fun hb => hn (L.at_most_one_of_base h hb))).of_mark h.feasible ho ht,
    (B.resolve_left (fun hb => hn (L.at_most_one_of_base h hb))).of_mark h.feasible ho hu⟩

end Tuza.ColorPlan
