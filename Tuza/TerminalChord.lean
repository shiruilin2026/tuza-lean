import Tuza.TerminalTips

/-! # The four remaining demands after using one chord (§5)

Using xy supplies the internal triangle axy. If no other chord is
present, only the two ends of the path bx, bz, cz, cy can have an
internal tip. Each end can lose at most the key of xy.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {E : Finset (Sym2 V)} {e f r k l : Sym2 V} {a b c x y z v : V}

/-- No graph edge on the extras other than xy is loose. -/
def OnlyXY (C : ColorPlan G F) (x y z : V) : Prop :=
  ∀ r ∈ tri x y z, r ∈ G.edgeSet → ∀ k, C.Tag r k → r = s(x, y)

namespace ThreeFrame
variable (M : C.ThreeFrame E a b c x y z) (h : IsFeasible (triangles G) F)
include M

/-- The inserted triangle avoids the omitted triangle and all four
remaining demands. -/
theorem chord_disjoint :
    Disjoint (tri a x y) (tri a b c ∪ {s(b, x),s(b, z),s(c, z),s(c, y)}) := by
  have hd := M.nodup
  simp at hd
  simp only [tri_edges,disjoint_union_right,disjoint_insert_left,disjoint_singleton_left,
    mem_insert,mem_singleton,Sym2.eq_iff]
  grind only

include h

theorem chord_triangle (hxy : s(x, y) ∈ G.edgeSet) : tri a x y ∈ triangles G := by
  have habx := (h.valid _ M.abx).subset (mem_singleton_self _)
  have hacy := (h.valid _ M.acy).subset (mem_singleton_self _)
  exact triangle_mem G (triangle_subset_edges G habx (tip_edge a b x)) hxy
    (show G.Adj a y from triangle_subset_edges G hacy (tip_edge a c y)).symm

/-- A chord gives the very same witness on the two demands at a. -/
theorem chord_witness (hxy : s(x, y) ∈ G.edgeSet) (hr : C.Tag s(x, y) k) :
    C.LooseKey s(a, x) k ∧ C.LooseKey s(a, y) k := by
  have ht := M.chord_triangle h hxy
  rw [book_sides] at ht
  exact ⟨⟨_,C.single_nonbase h M.acy (tip_edge _ _ _),_,hr,ht⟩,
    ⟨_,C.single_nonbase h M.abx (tip_edge _ _ _),_,hr,by rw [insert_comm]; exact ht⟩⟩

variable (onlyXY : C.OnlyXY x y z)
include onlyXY

/-- On the remaining path every possible internal witness is specified
by its demand, tip and tagged edge. -/
theorem internal_on_path
    (he : e ∈ ({s(b, x),s(b, z),s(c, z),s(c, y)} : Finset (Sym2 V)))
    (ht : {e,f,r} ∈ triangles G) (hr : C.Tag r k)
    (hvf : v ∈ f) (hvr : v ∈ r) (hv : v ∈ [a, b, c, x, y, z]) :
    r = s(x, y) ∧ ((e = s(b, x) ∧ v = y) ∨ (e = s(c, y) ∧ v = x)) := by
  have he' : e ∈ tri a b x ∪ tri a c y ∪ tri b c z := by
    simp only [mem_insert,mem_singleton] at he
    simp only [tri_edges,mem_union,mem_insert,mem_singleton]
    tauto
  have heq := onlyXY _ (M.internal_chord h he' ht hr hvf hvr hv)
    (triangle_subset_edges G ht (by simp)) _ hr
  refine ⟨heq,?_⟩
  obtain ⟨u,hu,hru⟩ := tip_end ht hvf hvr
  have hxy := hru.symm.trans heq
  have hd := M.nodup
  simp at hd
  rw [Sym2.eq_iff] at hxy
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl <;> rw [Sym2.mem_iff] at hu <;> grind only

theorem external_middle (he : e = s(b, z) ∨ e = s(c, z))
    (ht : {e,f,r} ∈ triangles G) (hr : C.Tag r k)
    (hvf : v ∈ f) (hvr : v ∈ r) : v ∉ [a, b, c, x, y, z] := by
  intro hv
  have hp : e ∈ ({s(b, x),s(b, z),s(c, z),s(c, y)} : Finset (Sym2 V)) := by
    simp only [mem_insert,mem_singleton]
    tauto
  have hh := (M.internal_on_path h onlyXY hp ht hr hvf hvr hv).2
  have hd := M.nodup
  simp at hd
  rcases he with rfl|rfl <;> simp only [Sym2.eq_iff] at hh <;> grind only

/-- Away from the chord's own key, every choice on any demand is external. -/
theorem external_other_key (hxy : C.Tag s(x, y) k) (hne : l ≠ k)
    (he : e ∈ tri a b x ∪ tri a c y ∪ tri b c z)
    (ht : {e,f,r} ∈ triangles G) (hr : C.Tag r l)
    (hvf : v ∈ f) (hvr : v ∈ r) : v ∉ [a, b, c, x, y, z] := by
  intro hv
  have heq := onlyXY _ (M.internal_chord h he ht hr hvf hvr hv)
    (triangle_subset_edges G ht (by simp)) _ hr
  exact hne (C.tag_unique h (heq ▸ hr) hxy)

/-- Two keys suffice for an external option. The predicate can restrict
the keys to basic witnesses, nonbase contacts, or a chosen reserve list. -/
theorem external_key {P : Sym2 V → Prop} (hxy : C.Tag s(x, y) k) (hp : Two P)
    (he : e ∈ tri a b x ∪ tri a c y ∪ tri b c z) :
    ∃ l, P l ∧ l ≠ k ∧ ∀ f r v, {e,f,r} ∈ triangles G → C.Tag r l →
      v ∈ f → v ∈ r → v ∉ [a, b, c, x, y, z] := by
  obtain ⟨l,hl,hne⟩ := hp.avoid k
  exact ⟨l,hl,hne,fun _ _ _ => M.external_other_key h onlyXY hxy hne he⟩

/-- An actual external witness from any two allowed contact keys. The
partner is either outside the ordinary bases or a released base. -/
theorem external_option {P : Sym2 V → Prop} (hxy : C.Tag s(x, y) k) (hp : Two P)
    (he : e ∈ tri a b x ∪ tri a c y ∪ tri b c z)
    (hlist : ∀ l, P l → C.AnyKey e l) :
    ∃ l, P l ∧ l ≠ k ∧ ∃ f r v, {e,f,r} ∈ triangles G ∧ C.Tag r l ∧
      v ∈ f ∧ v ∈ r ∧ v ∉ [a, b, c, x, y, z] ∧
      (f ∈ occupied (F \ C.B) \ bases (F \ C.B) ∨ (∃ d, C.Calls f d) ∧ C.Red r) := by
  obtain ⟨l,hl,hne,hout⟩ := M.external_key h onlyXY hxy hp he
  obtain ⟨f,r,ht,hr,hf⟩ : ∃ f r, {e,f,r} ∈ triangles G ∧ C.Tag r l ∧
      (f ∈ occupied (F \ C.B) \ bases (F \ C.B) ∨ (∃ d, C.Calls f d) ∧ C.Red r) := by
    rcases hlist l hl with ⟨f,hf,r,hr,ht⟩|⟨f,d,r,hf,hr,hred,ht⟩
    · exact ⟨f,r,ht,hr,.inl hf⟩
    · exact ⟨f,r,ht,hr,.inr ⟨⟨d,hf⟩,hred⟩⟩
  obtain ⟨v,hvf,hvr⟩ := common_vertex_in_triangle ht (by simp : f ∈ _) (by simp : r ∈ _)
  exact ⟨l,hl,hne,f,r,v,ht,hr,hvf,hvr,hout _ _ _ ht hr hvf hvr,hf⟩

end ThreeFrame
end Tuza.ColorPlan
