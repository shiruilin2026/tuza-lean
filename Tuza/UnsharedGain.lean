import Tuza.UnsharedPaid

/-! # Savings from a single refused long contact with the red of the short book -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

open Credits (halfPow bit)
variable {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}
    {R : Finset (Edges V)} (Q : X.Orders)

include h hi

set_option maxHeartbeats 700000 in
theorem saved_claim (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f g b d t) (ho : t ∉ extended G F)
    (he : C.fullTriangles m = ∅) (hg : C.fullTriangles g = {{g,a,r},{g,b,t}})
    (H : X.LocalDuty D L i f r t) (hn : t ≠ r)
    (hR : R ⊆ X.splitsLong D i f) (hs : C.exteriorBases f ∪ R = {{f,q,r}})
    (hcard : (C.exteriorBases f).card + R.card = 1)
    (hq : q ∈ C.blue) (ht : {f,q,r} ∈ triangles G)
    (hprice : savedPrice (X.splitsLong D i f).card (C.exteriorBases f).card +
      4 * (X.enabledOrders P i f).card ≤ 49/2) :
    X.MarkClaim K P D L i 86 := by
  obtain ⟨Y,hY,hy⟩ := A.short_home h J he hg K
  obtain ⟨U,hu,hfee,hdue⟩ := A.short_site h J ho K
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  let Z := X.savedHead D L Q i f g a b q R
  let B (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun coin σ c => if coin then oneShort g a r g b c ∪ Z w s c else Y c σ
  have hw : ∀ w, X.fixedLong D L Q i f w true ⊆ C.exteriorBases f :=
    X.fixed_at_head h D L A.first H
  apply X.claim_mark
  refine ⟨U,fun _ => Q,B,?_,?_,hu.safe⟩
  · have hp (w : JointDraw V) :
        (𝔼 s, markBill (C := C) (B w s)) + U.fee + 4 * (X.enabledOrders P i f).card ≤ 86 := by
      have hz := X.saved_rate h D L Q A.first hw hR hcard (A.shared_rate h J ho hn ht) w
      have hsum (s : Draw (ContactIndex V)) :
          (𝔼 c, ((oneShort g a r g b c ∪ Z w s c).card : ℚ)) ≤
          (𝔼 c, ((oneShort g a r g b c).card : ℚ)) + (𝔼 c, ((Z w s c).card : ℚ)) := by
        rw [←expect_add_distrib]
        exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
      have hv := expect_le_expect (s := univ) fun s _ => hsum s
      rw [expect_add_distrib,Fintype.expect_const] at hv
      simp only [B,markBill,↓reduceIte,Bool.false_eq_true,Fintype.expect_const,
        expect_add_distrib,← mul_expect,hfee]
      unfold Z at hv ⊢
      linarith only [hz,hprice,hy,hv,A.oneShort_mean g b]
    have hq' : X.totalOrders P Q ≤ 4 * (X.enabledOrders P i f).card :=
      X.regular_price h hi P i f
    rw [← Fintype.expect_const (ι := JointDraw V) (↑U.fee : ℝ), ← expect_add_distrib]
    rw [← Fintype.expect_const (ι := JointDraw V) (86 : ℝ)]
    refine expect_le_expect ?_
    intro w _
    have hreal := (Rat.cast_le (K := ℝ)).mpr (hp w)
    push_cast at hreal
    linarith only [hreal,hq']
  rintro w (_|_) σ c s T e k I hd hun ha
  · exact False.elim (hY c σ _ _ _ I hd hun ha)
  change Disjoint T (oneShort g a r g b c ∪ Z w s c) at ha
  have hp := I.2.2.1
  rw [A.face,mem_insert,mem_insert,mem_singleton] at hp
  rcases hp with hp|hp|hp <;> subst e
  · have hh := X.saved_permit h K D L Q A.first hq hw hR hs I hd hun ha
    refine .inr ⟨hh.2.1,fun ht => ⟨(X.adjacent_iff h I (A.single_partner h hh.1) ht).mpr ?_,
      hh.2.2 ht⟩⟩
    have hc : X.AllowedHeads i (C.basicTriangles f) := by
      refine X.basic_guarded h rfl A.first ?_
      intro W e k W' hk hd
      exact A.guard_addition h hi W' hk hd J.edge J.other (J.exterior ho)
    intro hm
    simpa [Near] using hc T hh.1 I hd hm
  · have hm := I.full
    rw [hg,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · have hA := BlockKit.unpaid_act hun (C.single_edge_blue h.feasible A.single A.second)
        (C.nonbase_blue A.ordinary.nonbase)
      exact False.elim ((A.oneShort_hits J ho c hA).1 (ha.mono_right subset_union_left))
    have hB := BlockKit.unpaid_act hun (C.single_edge_blue h.feasible A.single J.edge)
      (J.call.blue h.feasible)
    exact .inl (hdue σ c hun (fun h => (A.oneShort_hits J ho c h).2 hB
      (ha.mono_right subset_union_left)))
  exact False.elim (notMem_empty _ (he ▸ I.full))

end
end Tuza.ColorPlan.RegularIndex
