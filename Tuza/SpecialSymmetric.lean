import Tuza.SpecialBase

/-! # The last two-special-base case in Lemma 7.1 -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {P Q : PageGroup (Sym2 V)}
    {x y z u v w a b j l t q n : V} {k : Sym2 V}

/-- The tip of a base contact at xz cannot be the third vertex of
the original single. -/
theorem HasBaseTip.off_single (X : C.HasBaseTip x z n)
    (h : IsFeasible (triangles G) F) (hs : {tri x y z} ∈ F) : n ≠ y := by
  rintro rfl
  obtain ⟨_,f,d,r,_,hr,he⟩ := X
  have hm : r ∈ tri x z n := by simp [he]
  rw [tri_swap,tri_rotate] at hm
  exact C.red_out h hr (IsFeasible.single_sub (C.single_ordinary hs) hm)

namespace Twin

/-- If three distinct basic tips are unavailable, the long pairs
coincide. A base contact on one demand avoids both shared tips. -/
theorem common (D : C.Twin P Q u v w x y z a b z) (h : IsOptimal (triangles G) F)
    (L : C.SpecialLists x y z) (R : C.SpecialLists a b z) : False := by
  obtain ⟨hb,_,t,q,⟨htx,hty⟩,⟨hqx,hqy⟩,htq⟩ :=
    L.narrow (D.common_narrow h L R) h D.left.single
  obtain ⟨_,hb',p,m,hp,hm,hpm⟩ := R.narrow (D.flip.common_narrow h R L) h D.right.single
  have short (c) (hc : C.BasicTipKey a z c s(z,c)) : c = t ∨ c = q := by
    by_contra! hn
    exact D.common_three h htx.openTip hqy.openTip ⟨_,hc⟩ htq hn.1.symm hn.2.symm
      (.of_out htx.2.1)
  have ht' : C.BasicTipKey a z t s(z,t) ∧ C.BasicTipKey b z t s(z,t) := by
    rcases short p hp.1 with rfl|h1
    · exact hp
    rcases short m hm.1 with rfl|h2
    · exact hm
    exact False.elim (hpm (h1.trans h2.symm))
  have hY := hqy.core_or_external hqx h D.left.single hb
  have hZ := ht'.1.core_or_external ht'.2 h (by rw [tri_swap]; exact D.right.single) hb'
  obtain ⟨k,hk⟩ := hb
  obtain ⟨n,X⟩ := hk.tip
  have hnt : n ≠ t := fun he =>
    X.not_basic h D.left.single (tip_edge _ _ _) ⟨_,he.symm ▸ htx⟩
  have hnq : n ≠ q := fun he =>
    X.not_basic h D.left.single (tip_edge _ _ _) ⟨_,he.symm ▸ hqx⟩
  have hny := X.off_single h.feasible D.left.single
  have hxa := D.corners h.feasible (.inl rfl) (.inl rfl)
  have hna : n ≠ a := by
    have hn := X.other_single h.feasible D.right.single
      (disjoint_left.mp (D.separate h.feasible) (tip_edge _ _ _))
    rintro rfl
    exact disjoint_left.mp hn (by simp [tri] : s(z,n) ∈ _) (by rw [Sym2.eq_swap]; exact tip_edge _ _ _)
  have hst := tri_distinct ((h.feasible.valid _ D.left.single).subset (mem_singleton_self _))
  have hut := tri_distinct ((h.feasible.valid _ D.right.single).subset (mem_singleton_self _))
  have hX := tri_distinct X.1
  have hY' := hqy.openTip.off h.feasible D.left.single (by simp [tri])
  have hZ' := D.flip.common_tip h (.inl rfl) ht'.1.openTip
  simp only [Off] at hY' hZ'
  refine D.use_base h X hqy ht'.1 hY hZ ?_ ?_ htq.symm
  all_goals
    simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
      Sym2.eq_iff]
    grind only

/-- There cannot be two selected books on a triangle whose third
edge is exterior. This includes all identifications of extra vertices. -/
theorem impossible (D : C.Twin P Q u v w x y z a b j) (h : IsOptimal (triangles G) F)
    (L : C.SpecialLists x y z) (R : C.SpecialLists a b j) : False := by
  by_cases hz : z = a ∨ z = b
  · exact D.at_endpoint h hz L R
  by_cases hj : j = x ∨ j = y
  · exact D.flip.at_endpoint h hj R L
  by_cases he : j = z
  · subst j
    exact D.common h L R
  exact D.apart h L R ⟨(not_or.mp hj).1,(not_or.mp hj).2,he⟩ (not_or.mp hz)

end Twin
end Tuza.ColorPlan
