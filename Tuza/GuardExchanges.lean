import Tuza.GuardRows

/-! # Three target exchanges in the proof of Lemma 6.4 -/
namespace Tuza.IsOptimal
open Finset Sym2 Replacement
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {P : PageGroup (Sym2 V)}
    {u v x w y r b c t k a : V}

/-- The first source is based on yr. Either orientation of the
target through t supplies xct and tk. -/
theorem guard_yr (h : IsOptimal (triangles G) F)
    (hs : {tri u v x} ∈ F) (ht : {tri u w y} ∈ F)
    (hi : {tri y r x,tri y r c} ∈ F) (hj : {tri w b t,tri w b k} ∈ F)
    (hp : P ∈ F) (hp₁ : tri x c t ∈ P) (hp₂ : s(t,k) ∈ support P)
    (hw : s(v,w) ∈ G.edgeSet ∧ s(v,w) ∉ occupied F)
    (hr : s(u,r) ∈ G.edgeSet ∧ s(u,r) ∉ occupied F)
    (hb : s(y,b) ∈ G.edgeSet ∧ s(y,b) ∉ occupied F)
    (hn : [u,v,x,w,y,r,b,c,t,k].Nodup) : False := by
  have L := (((((Replacement.single u v w).join (Replacement.single b w y)).join
    (Replacement.single c r y)).join (Replacement.single c t x)).join
    (Replacement.book k t b w)).join (Replacement.book u x r y)
  refine h.no_guard_row hs ht hi hj hp hw hr hb L ?_ ?_
  · simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at hn
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.nodup_nil,
      List.mem_cons,List.not_mem_nil,Sym2.eq_iff]
    grind only
  intro e he
  have hp₃ : tri x c t ⊆ support P := subset_support hp₁
  have hm : e ∈ tri x c t ∨ e = s(t,k) → e ∈ support P :=
    fun hh => hh.elim (fun h' => hp₃ h') (fun h' => h'.symm ▸ hp₂)
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at he
  simp only [support_pair,mem_union,book_sides,mem_insert,mem_singleton] at hm ⊢
  grind only [Sym2.eq_swap]


/-- The second source is based on yb and the target on ax. -/
theorem guard_ax (h : IsOptimal (triangles G) F)
    (hs : {tri u v x} ∈ F) (ht : {tri u w y} ∈ F)
    (hi : {tri u r a,tri u r c} ∈ F) (hj : {tri y b x,tri y b t} ∈ F)
    (hp : {tri a x c,tri a x t} ∈ F)
    (hw : s(v,w) ∈ G.edgeSet ∧ s(v,w) ∉ occupied F)
    (hr : s(y,r) ∈ G.edgeSet ∧ s(y,r) ∉ occupied F)
    (hb : s(w,b) ∈ G.edgeSet ∧ s(w,b) ∉ occupied F)
    (hn : [u,v,x,w,y,r,b,a,c,t].Nodup) : False := by
  have L := (((((Replacement.single a c r).join (Replacement.single b w y)).join
    (Replacement.single r u y)).join (Replacement.single u v w)).join
    (Replacement.book u x a c)).join (Replacement.book t x b y)
  refine h.no_guard_row hs ht hi hj hp hw hr hb L ?_ ?_
  · simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at hn
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.nodup_nil,
      List.mem_cons,List.not_mem_nil,Sym2.eq_iff]
    grind only
  intro e he
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at he
  simp only [support_pair,mem_union,book_sides,mem_insert,mem_singleton]
  grind only [Sym2.eq_swap]

/-- The second source is based on yb and the target on at. -/
theorem guard_at (h : IsOptimal (triangles G) F)
    (hs : {tri u v x} ∈ F) (ht : {tri u w y} ∈ F)
    (hi : {tri u r a,tri u r c} ∈ F) (hj : {tri y b x,tri y b t} ∈ F)
    (hp : {tri a t c,tri a t x} ∈ F)
    (hw : s(v,w) ∈ G.edgeSet ∧ s(v,w) ∉ occupied F)
    (hr : s(y,r) ∈ G.edgeSet ∧ s(y,r) ∉ occupied F)
    (hb : s(w,b) ∈ G.edgeSet ∧ s(w,b) ∉ occupied F)
    (hn : [u,v,x,w,y,r,b,a,c,t].Nodup) : False := by
  have L := (((((Replacement.single a c t).join (Replacement.single a u x)).join
    (Replacement.single b w y)).join (Replacement.single u v w)).join
    (Replacement.book t x b y)).join (Replacement.book r u c y)
  refine h.no_guard_row hs ht hi hj hp hw hr hb L ?_ ?_
  · simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at hn
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.nodup_nil,
      List.mem_cons,List.not_mem_nil,Sym2.eq_iff]
    grind only
  intro e he
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at he
  simp only [support_pair,mem_union,book_sides,mem_insert,mem_singleton]
  grind only [Sym2.eq_swap]

end Tuza.IsOptimal
