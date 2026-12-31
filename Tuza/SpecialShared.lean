import Tuza.SpecialDouble

/-! # A triangle through both sets of demands (§7.1) -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F} {P Q : PageGroup (Sym2 V)}
    {x y z u v w a b j l m t q n : V} {r s k : Sym2 V}

/-- A basic witness, or a choice of reserves avoiding one block. -/
def Flexible (C : ColorPlan G F) (x z : V) : Prop :=
  ∀ k, ∃ t r, C.OpenTip x z t r ∧ C.Separate r k

theorem SpecialLists.left_flex (L : C.SpecialLists x y z) : C.Flexible x z := by
  obtain ⟨t,_,⟨r,ht⟩,_⟩ := L.first
  exact fun _ => ⟨t,r,ht.openTip,.of_out ht.2.1⟩

theorem SpecialLists.right_flex (L : C.SpecialLists x y z) (h : IsFeasible (triangles G) F) :
    C.Flexible y z := by
  intro k
  rcases L.second with ⟨t,r,ht⟩|hr
  · exact ⟨t,r,ht.openTip,.of_out ht.2.1⟩
  obtain ⟨t,q,r,s,ht,hq,_,hsep,_⟩ := hr.options h
  by_cases hn : C.Separate r k
  · exact ⟨t,r,ht,hn⟩
  obtain ⟨i,hi,hri,hki⟩ := Separate.failed hn
  exact ⟨q,s,hq,Separate.other h hsep hi hri hki⟩

theorem SpecialFrame.pair_avoiding (J : C.SpecialFrame P u v w x y z)
    (h : IsOptimal (triangles G) F) (L : C.SpecialLists x y z)
    (hk : z ≠ w ∨ k ∉ extended G F) :
    ∃ t q r s, C.Pick u w x y z x t r ∧ C.Pick u w x y z y q s ∧
      t ≠ q ∧ C.Separate r s ∧ C.Separate r k ∧ C.Separate s k := by
  rcases hk with hz|hk
  · obtain ⟨q,s,hq,hsk⟩ := L.right_flex h.feasible k
    obtain ⟨t,⟨r,ht⟩,hne⟩ := L.first.avoid q
    exact ⟨t,q,r,s,⟨.inl rfl,ht.openTip,fun he => False.elim (hz he)⟩,
      ⟨.inr rfl,hq,fun he => False.elim (hz he)⟩,hne,
      .of_out ht.2.1,.of_out ht.2.1,hsk⟩
  obtain ⟨t,q,r,s,ht,hq,hne,hsep,ha,hb⟩ := J.choose_pair h L
  exact ⟨t,q,r,s,⟨.inl rfl,ht,ha⟩,⟨.inr rfl,hq,hb⟩,hne,hsep,
    (Separate.of_out hk).flip,(Separate.of_out hk).flip⟩

namespace Twin
variable (D : C.Twin P Q u v w x y z a b j)
include D

/-- An isolated witness on the right, together with a compatible
pair on the left, gives the three-witness contradiction. -/
theorem isolated (h : IsOptimal (triangles G) F) (L : C.SpecialLists x y z)
    (Z : C.Pick w u a b j m n k) (hk : z ≠ w ∨ k ∉ extended G F)
    (hm : Off m x y z) (hj : Off j x y z) (hn : Off n x y z) : False := by
  obtain ⟨t,q,r,s,X,Y,htq,hrs,hrk,hsk⟩ := D.left.pair_avoiding h L hk
  refine D.three h X Y Z htq ?_ ?_ hrs hrk hsk
  all_goals
    simp only [Off] at hm hj hn
    simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
      Sym2.eq_iff]
    grind only

theorem extra_away (h : IsFeasible (triangles G) F) (hz : z = a ∨ z = b) :
    Off j x y z := by
  have hs := D.separate h
  have hj : s(z,j) ∈ tri a b j := by rw [book_sides]; rcases hz with rfl|rfl <;> simp
  have hn := disjoint_right.mp hs hj
  have hT := tri_distinct ((h.valid _ D.right.single).subset (mem_singleton_self _))
  simp only [Off]
  simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff] at hn
  grind only

/-- The shared triangle is inserted for three points. A companion
witness is available even if the shared triangle uses a block. -/
theorem shared (h : IsOptimal (triangles G) F) (hz : z = a ∨ z = b)
    (hy : C.Flexible y z) (he : s(x,j) ∈ G.edgeSet) (hk : C.Tag s(x,j) k) : False := by
  have hj := D.extra_away h.feasible hz
  have hw : z ≠ w := by
    have hu := D.right.toClosingSite.base_outside h.feasible
    simp only [Off] at hu
    grind only
  have h₁ := tip_edge x y z
  have h₂ : s(z,j) ∈ tri a b j := by rw [book_sides]; rcases hz with rfl|rfl <;> simp
  have hX : tri x z j ∈ triangles G := triangle_mem G
    (show G.Adj x z from triangle_subset_edges G
      ((h.feasible.valid _ D.left.single).subset (mem_singleton_self _)) h₁)
    (show G.Adj z j from triangle_subset_edges G
      ((h.feasible.valid _ D.right.single).subset (mem_singleton_self _)) h₂)
    (show G.Adj x j from he).symm
  have X : C.OpenTip x z j s(x,j) :=
    ⟨hX,⟨k,hk⟩,_,C.single_nonbase h.feasible D.right.single h₂,
      by rw [book_sides,pair_comm (s(x,j))]⟩
  obtain ⟨t,r,Y,hsep⟩ := hy s(x,j)
  have hne : j ≠ t := by
    rintro rfl
    obtain ⟨l,hl⟩ := Y.classed
    obtain ⟨f,_,hf⟩ := X.edge
    obtain ⟨g,_,hg⟩ := Y.edge
    have hu := X.ends hf
    have hv := Y.ends hg
    have heq := (C.same_tip_tag h D.left.single h₁ (by simp [tri] : s(y,z) ∈ tri x y z)
      (hf ▸ X.triangle) (hg ▸ Y.triangle) hk hl hu.1 hu.2 hv.1 hv.2).1
    have hd := tri_distinct ((h.feasible.valid _ D.left.single).subset (mem_singleton_self _))
    have hside := Y.side
    rcases hside with hside|hside <;> rw [hside,Sym2.eq_iff] at heq <;> grind only
  have hd := X.separate_demands Y h.feasible D.left.single hne
  have X' : C.Pick u w x y z x j s(x,j) := ⟨.inl rfl,X,fun hh => False.elim (hw hh)⟩
  have Y' : C.Pick u w x y z y t r := ⟨.inr rfl,Y,fun hh => False.elim (hw hh)⟩
  obtain ⟨H,ho,hsub,hback,hr,hx⟩ := C.expose_separated h Y.classed X.classed hsep
  obtain ⟨A,M⟩ := D.rotate h.feasible ho.feasible hsub hback
  have hclear : Disjoint (tri x z j) (occupied A) := by
    rw [book_sides,disjoint_insert_left,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨M.left _ (.inl rfl),fun hm => hx (M.support hm),M.right _ hz⟩
  have htx := D.misses h.feasible X'
  have hty := D.misses h.feasible Y'
  have hp := ((empty_packing _).insert hX (by simp)).insert D.left.triangle (by simpa using htx)
  have hq := (empty_packing _).insert Y.triangle (by simp)
  have hnt : tri u v w ≠ tri x z j := fun heq =>
    disjoint_left.mp htx (tip_edge _ _ _) (heq ▸ tip_edge _ _ _)
  refine ho.gain_after_change (triangles_triple G) M.feasible hp hq ?_ ?_ ?_ ?_ (.inr ?_)
  · simp [hty,hd]
  · simp [M.free,hclear]
  · simpa using D.paid h ho.feasible hsub M Y' hr
  · simp [hnt]; have := M.score_eq; omega
  · simp [hnt]; have := M.score_eq; omega

theorem no_shared (h : IsOptimal (triangles G) F) (hz : z = a ∨ z = b)
    (L : C.SpecialLists x y z) (hl : l = x ∨ l = y)
    (he : s(l,j) ∈ G.edgeSet) (hk : C.Tag s(l,j) k) : False := by
  rcases hl with rfl|rfl
  · exact D.shared h hz (L.right_flex h.feasible) he hk
  · exact D.swap.shared h hz L.left_flex he hk

/-- The extra vertex coinciding with a closing endpoint exhausts
the case of two singles meeting at just such a vertex. -/
theorem at_endpoint (h : IsOptimal (triangles G) F) (hz : z = a ∨ z = b)
    (L : C.SpecialLists x y z) (R : C.SpecialLists a b j) : False := by
  have hj := D.extra_away h.feasible hz
  have hw : z ≠ w := by
    have hu := D.right.toClosingSite.base_outside h.feasible
    simp only [Off] at hu
    grind only
  obtain ⟨t,q,r,s,ht,hq,_,_,ha,hb⟩ := D.right.choose_pair h R
  have hm : ∃ m n k, C.Pick w u a b j m n k ∧ m ≠ z := by
    have hn := (tri_distinct ((h.feasible.valid _ D.right.single).subset (mem_singleton_self _))).1
    rcases hz with rfl|rfl
    · exact ⟨b,q,s,⟨.inr rfl,hq,hb⟩,hn.symm⟩
    · exact ⟨a,t,r,⟨.inl rfl,ht,ha⟩,hn⟩
  obtain ⟨m,n,k,Z,hmz⟩ := hm
  have hm' : Off m x y z :=
    ⟨(D.corners h.feasible (.inl rfl) Z.side).symm,
      (D.corners h.feasible (.inr rfl) Z.side).symm,hmz⟩
  have hn (hl : n = x ∨ n = y) : False := by
    obtain ⟨l,hk⟩ := Z.witness.classed
    rcases Z.witness.side with he|he
    · have hmn := triangle_subset_edges G Z.witness.triangle (tip_edge m j n)
      rw [he,Sym2.eq_swap] at hk
      rw [Sym2.eq_swap] at hmn
      exact D.cross h hl Z.side hmn hk
    have hjn := triangle_subset_edges G Z.witness.triangle (by simp [tri] : s(j,n) ∈ tri m j n)
    rw [he,Sym2.eq_swap] at hk
    rw [Sym2.eq_swap] at hjn
    exact D.no_shared h hz L hl hjn hk
  have hside := Z.side
  have he : s(m,j) ∈ tri a b j := by rw [book_sides]; rcases hside with rfl|rfl <;> simp
  have ho := Z.witness.off h.feasible D.right.single he
  refine D.isolated h L Z (.inl hw) hm' hj ⟨fun he => hn (.inl he),fun he => hn (.inr he),?_⟩
  simp only [Off] at ho
  grind only

end Twin
end Tuza.ColorPlan
