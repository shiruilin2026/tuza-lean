import Tuza.RegularTwo

/-! # Type one. The second spoke of a neighboring choice -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z u v d t b a : V} {i j p : PageGroup (Sym2 V)}
    {S T R U : Finset (Sym2 V)} {m r w e f : Sym2 V}

theorem Regular.other_edge (M : C.Regular T m R) (hb : s(b,d) ∈ R.erase m)
    (hf : s(y,d) ∈ R.erase m) (hn : s(b,d) ≠ s(y,d)) : m = s(b,y) := by
  have he : (R.erase m) = {s(b,d),s(y,d)} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hb (singleton_subset_iff.mpr hf))
      (by rw [M.count,card_pair hn])
  have ht := M.triangle
  have hh : {s(b,d),s(y,d),m} ∈ triangles G := by
    rw [show ({s(b,d),s(y,d),m} : Finset _) = insert m {s(b,d),s(y,d)} by
      ext; simp only [mem_insert,mem_singleton]; tauto,← he,insert_erase M.chosen]
    exact ht
  obtain ⟨l,p,q,ha,hb,hm,_⟩ := named_contact hh rfl
  rw [Ne] at hn
  rw [Sym2.eq_iff] at ha hb hn
  rw [hm,Sym2.eq_iff]
  grind only

theorem Pages.no_companion (P : C.Pages x b d u) (h : IsFeasible (triangles G) F)
    (M : C.Regular T m R) (hb : s(b,d) ∈ R.erase m)
    (hf : f ∈ R.erase m) (hcf : f ∈ C.conflictSet s(x,d)) : False := by
  have hp := (mem_filter.mp P.mem).1
  have hx : s(x,d) ∈ support (pairBook x b d u) := by simp [pairBook,book_sides]
  have hbd : s(b,d) ∈ support (pairBook x b d u) := by simp [pairBook,book_sides]
  have hh : f ∈ support (pairBook x b d u) := by
    rcases mem_conflictSet.mp hcf with rfl|⟨_,g,hg,hxg,hfg,_⟩
    · exact hx
    obtain rfl := (h.mono sdiff_subset).owner hg hp hxg hx
    exact hfg
  have hO : IsFeasible (triangles G) (F \ C.B) := h.mono sdiff_subset
  obtain rfl := card_le_one.mp (M.one_spoke hO (Subset.refl _) hp)
    _ (mem_inter.mpr ⟨hf,hh⟩) _ (mem_inter.mpr ⟨hb,hbd⟩)
  have hd := P.distinct h
  rcases mem_conflictSet.mp hcf with he|⟨hn,ho⟩
  · rw [Sym2.eq_iff] at he
    grind only
  have he := P.opposite h ho hn
  simp only [Sym2.eq_iff] at he
  grind only

theorem CommonContact.right_conflict
    (A : C.CommonContact (tri x y z) T s(y,z) w r)
    (h : IsOptimal (triangles G) F) (L : C.Regular (tri x y z) s(x,y) (tri x y d))
    (B : C.SpokeAt x z u) (he : s(z,u) ∉ extended G F)
    (P : C.Pages x b d u) (M : C.Regular T m R) (hn : s(y,u) ∉ T)
    (hs : C.BookRows x y z d i j) :
    s(b,d) ∈ R.erase m ∧ ∃ f ∈ R.erase m, f ∈ C.conflictSet s(y,d) ∧ s(b,d) ≠ f := by
  have hb := A.force_first h hs B he M hn P.reverse
  obtain ⟨e,he,f,hf,hcf⟩ := A.conflict h L M
  rw [mem_erase,book_sides,mem_insert,mem_insert,mem_singleton] at he
  rcases he.2.resolve_left he.1 with rfl|rfl
  · exact (P.no_companion h.feasible M hb hf hcf).elim
  refine ⟨hb,f,hf,hcf,?_⟩
  intro heq
  have ho : IsFeasible (triangles G) (F \ C.B) := h.feasible.mono sdiff_subset
  have hQ := hs.choice
  have hj := (mem_filter.mp hQ.right).1
  have hfq : f ∈ support j := by
    rcases mem_conflictSet.mp hcf with rfl|⟨_,g,hg,hyg,hfg,_⟩
    · exact hQ.second
    exact ho.owner hg hj hyg hQ.second ▸ hfg
  have hi := (mem_filter.mp hQ.left).1
  have hip := ho.owner hi (mem_filter.mp P.mem).1 hQ.first (by simp [pairBook,book_sides])
  exact hQ.diff (hip.trans (ho.owner (mem_filter.mp P.mem).1 hj
    (by rw [← heq]; simp [pairBook,book_sides] : f ∈ support _) hfq))

/-- When the opposite page is based at y, the other edge cannot use its
new tip t. Meeting bd at b would make a book edge the unused edge. -/
theorem Pages.first_unused (Q : C.Pages y a d t) (h : IsFeasible (triangles G) F)
    (M : C.Regular T m R) (hb : s(b,d) ∈ R.erase m) (hf : f ∈ R.erase m)
    (hcf : f ∈ C.conflictSet s(y,d)) (hne : s(b,d) ≠ f)
    (hout : s(b,d) ∉ support (pairBook y a d t)) : m = s(b,y) := by
  rcases mem_conflictSet.mp hcf with rfl|⟨hn,ho⟩
  · exact M.other_edge hb hf hne
  have hyb : b ≠ y := fun heq => hout (by simp [heq,pairBook,book_sides])
  have hab : b ≠ a := fun heq => hout (by simp [heq,pairBook,book_sides])
  obtain ⟨l,hl,hl'⟩ := common_vertex_in_triangle M.triangle (mem_erase.mp hb).2 (mem_erase.mp hf).2
  have hd := Q.distinct h
  rcases Q.opposite h ho hn with rfl|rfl
  · rw [Sym2.mem_iff] at hl hl'
    have heq : b = t := by grind only
    subst t
    rw [eq_swap (a := b) (b := d)] at hb hne
    have hmy := M.other_edge hb hf hne
    exact ((Q.spoke h).rev.off_single M.single (hmy ▸ M.unused)).elim
  rw [Sym2.mem_iff] at hl hl'
  have heq : b = t := by grind only
  subst t
  rw [eq_swap (a := b) (b := d)] at hb hne
  have hma := M.other_edge hb hf hne
  exact ((Q.flip.spoke h).rev.off_single M.single (hma ▸ M.unused)).elim

/-- When the opposite page is based at d, only the two tips of this
book can be the second endpoint of the neighboring unused edge. -/
theorem Pages.second_unused (Q : C.Pages d a y t) (h : IsFeasible (triangles G) F)
    (M : C.Regular T m R) (hb : s(b,d) ∈ R.erase m) (hf : f ∈ R.erase m)
    (hcf : f ∈ C.conflictSet s(y,d)) (hne : s(b,d) ≠ f)
    (hout : s(b,d) ∉ support (pairBook d a y t)) : m = s(b,y) ∨ m = s(b,t) := by
  rcases mem_conflictSet.mp hcf with rfl|⟨hn,ho⟩
  · exact .inl (M.other_edge hb hf hne)
  have hbt : b ≠ t := fun heq => hout (by simp [heq,pairBook,tri])
  have hab : b ≠ a := fun heq => hout (by rw [eq_swap]; simp [heq,pairBook,tri])
  have hd := Q.distinct h
  rw [eq_swap (a := y) (b := d)] at ho
  rcases Q.opposite h ho hn with rfl|rfl
  · rw [eq_swap (a := d) (b := t)] at hf hne
    exact .inr (M.other_edge hb hf hne)
  obtain ⟨l,hl,hl'⟩ := common_vertex_in_triangle M.triangle (mem_erase.mp hb).2 (mem_erase.mp hf).2
  rw [Sym2.mem_iff] at hl hl'
  grind only

end Tuza.ColorPlan
