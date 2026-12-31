import Tuza.Draft20Partition
import Tuza.Draft21Result
import Tuza.UnsharedExterior
import Tuza.Draft18Geometry
import Tuza.LocalNamed
import Tuza.PrimeGeometry
import Tuza.Late21Geometry

/-! # §§15–17, 19, 21. The actual singles outside the first two families

Classify by the lengths and the complete lists. In particular the
K exception is excluded by membership in the selected family, before
making any comparison of costs. A D′ outcome supplies the client
directly, including a possible absent or marked base addition.
-/
namespace Tuza.ColorPlan.RegularIndex.Draft14
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {i : Fin (singleCount F)} {e f g k r p d t : Sym2 V} {u v x : V}

theorem no_K20 (hm : i ∈ late X) :
    ¬∃ f g m a r j, C.KMember (X.entry i) f g m a r j := by
  obtain ⟨hf,hn⟩ := mem_filter.mp (late_out X hm)
  rw [X.main_eq] at hn
  have hy : X.entry i ∉ X.chosenY := fun hh => hn (mem_union_left _ (mem_union_left _ hh))
  exact fun hh => hn (mem_union_left _
    (mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ hf,hy,hh⟩)))

theorem no_ordinary20 (hm : i ∈ late X) : ¬C.OuterDesignations (X.entry i) := by
  obtain ⟨hu,hn⟩ := mem_sdiff.mp (mem_sdiff.mp hm).1
  exact fun H => hn (mem_filter.mpr ⟨hu,.inr H⟩)

include h hi in
theorem list20 (hm : i ∈ late X) : C.OuterCase (X.entry i) := by
  rcases later_cases X h hi hm with ⟨a,x,y,he,A,hh,H⟩|⟨a,x,y,u,he,A,hx,hy⟩
  · rw [he]
    rcases H with ⟨hl,hf,hg⟩|⟨hl,hf,_⟩|⟨hl,hf,_⟩|⟨hf,_⟩
    · exact A.outer_short h hl hf hg
    · exact A.outer_small h hl hf
    · exact A.outer_small h hl hf
    omega
  exact .fan he ⟨A,hx,hy⟩

inductive LateRow (X : C.RegularIndex) (i : Fin (singleCount F)) : Prop where
  | prime : (∃ A : Draft19.Client C (X.entry i), SinglePartner F (X.entry i) A.request) →
      LateRow X i
  | paired {e r : Sym2 V} : C.LatePair (X.entry i) e r → LateRow X i
  | original {e f g r t : Sym2 V} : C.TripleOne (X.entry i) e f g r t →
      C.fullTriangles f = C.basicTriangles f → C.fullTriangles g = C.basicTriangles g →
      C.baseTriangles e = ∅ → X.LocalPay {i} 86 9 1 → LateRow X i
  | duo : i ∈ Draft21.sites X → LateRow X i
  | spoke {e : Sym2 V} : X.GiantLong i e → LateRow X i
  | double {u v x : V} {p r : Sym2 V} : X.entry i = tri u v x → C.MultipleLengths u v x →
      C.fullTriangles s(u,v) = ∅ → C.Primary s(u,x) p r → C.OrdinarySpoke p →
      (C.baseTriangles s(u,x)).card = 2 → C.baseTriangles s(v,x) = ∅ → LateRow X i
  | multiple {u v x : V} {p r : Sym2 V} : X.entry i = tri u v x → C.MultipleLengths u v x →
      C.fullTriangles s(u,v) = ∅ → C.Primary s(u,x) p r →
      SinglePartner F (tri u v x) {s(u,x),p,r} → (C.baseTriangles s(u,x)).card = 2 →
      (C.exteriorBases s(v,x)).card ≤ (C.exteriorBases s(u,x)).card → LateRow X i
  | many {u v x : V} : X.entry i = tri u v x → C.MultipleLengths u v x →
      C.fullTriangles s(u,v) = ∅ → 3 ≤ (C.baseTriangles s(u,x)).card →
      (C.fullTriangles s(v,x)).card ≤ 3 → C.baseTriangles s(v,x) = ∅ →
      (∃ c, C.BasicKey s(u,x) s(x,c) ∧ C.BasicKey s(v,x) s(x,c)) → LateRow X i
  | different {e f g r p d t : Sym2 V} : C.ThirdGrowth (X.entry i) e f g r →
      C.SideBase (X.entry i) e g p d t → t ∉ extended G F → t ≠ r →
      C.fullTriangles g = {{g,p,t}} → C.basicKeys e = {r,t} →
      (∀ K : C.BlockKit, K.DuoPlan (X.entry i) (fun _ _ => False) 0) → LateRow X i
  | shared {e f g r p d b l t : Sym2 V} : C.ThirdGrowth (X.entry i) e f g r →
      C.SideBase (X.entry i) e g p d r → C.SideBase (X.entry i) e f b l t →
      C.fullTriangles g = {{g,p,r}} → C.fullTriangles f \ C.basicTriangles f = {{f,b,t}} →
      C.Paired d l → C.baseTriangles e = ∅ →
      (∀ K : C.BlockKit, K.DuoPlan (X.entry i) (fun _ _ => False) 0) → LateRow X i

include h in
theorem triple20 (hm : i ∈ late X) (A : C.TripleOne (X.entry i) e f g r t) :
    LateRow X i := by
  by_cases hf : C.fullTriangles f = C.basicTriangles f
  case neg => exact .paired (A.toLatePair h hf)
  by_cases hg : C.fullTriangles g = C.basicTriangles g
  case neg => exact .paired (A.swap.toLatePair h hg)
  obtain ⟨p,H⟩ := A.first.basic.primary
  obtain ⟨q,J⟩ := A.second.basic.primary
  by_cases hp : SinglePartner F (X.entry i) {f,p,r}
  case neg =>
    exact .original A hf hg (A.no_long_base h H.basic hp)
      (X.class_I_local h A hf hg H.basic hp)
  by_cases hq : SinglePartner F (X.entry i) {g,q,r}
  case neg =>
    exact .original A.swap hg hf (A.swap.no_long_base h J.basic hq)
      (X.class_I_local h A.swap hg hf J.basic hq)
  apply False.elim
  apply no_ordinary20 X hm
  refine .inl ⟨_,_,⟨hp,hq,_,_,h.feasible.occupied_edges (IsFeasible.single_sub A.single A.long),
    ⟨_,_,H.payment h J A.single A.left A.right A.fg⟩,?_⟩,H.open_triad,J.open_triad⟩
  intro T m k I
  have hd := I.2.2.1
  rw [A.edges_eq h,mem_insert,mem_insert,mem_singleton] at hd
  rcases hd with hd|rfl|rfl
  · exact .inl hd
  · exact .inr (.inl (H.singleton (A.first.count A.single A.left) (hf ▸ I.full)))
  exact .inr (.inr (J.singleton (A.second.count A.single A.right) (hg ▸ I.full)))

include h in
theorem short20 (hm : i ∈ late X) (A : C.ThirdGrowth (X.entry i) e f g r)
    (hem : C.fullTriangles g = ∅) (hc : (C.baseTriangles f).card ≤ 1)
    (B : C.Primary f p r) (hp : C.OrdinarySpoke p ∨ SinglePartner F (X.entry i) {f,p,r}) :
    LateRow X i := by
  rcases hp with hp|hp
  · obtain ⟨j,b,l,t,Y,J,ho,hf⟩ := A.spoke_outside h hem hc B hp (no_K20 X hm)
    refine .spoke (e := e) ⟨f,g,r,p,j,f,b,l,t,Y,J,ho,.inl rfl,?_⟩
    intro m hu hne T ht
    rcases (A.location h hu).resolve_left hne with rfl|rfl
    · simpa only [hf,mem_insert,mem_singleton] using ht
    exact (notMem_empty _ (hem ▸ ht)).elim
  by_cases ho : ∃ b l t, C.SideBase (X.entry i) e f b l t ∧ t ∉ extended G F
  · obtain ⟨b,l,t,J,ht⟩ := ho
    exact .prime ⟨Draft19.exteriorClient h (A.same_rule h B hp hem hc J ht) A.fg.symm,hp⟩
  exact .prime ⟨Draft19.collectiveClient h A B hem hc ho,hp⟩

include h hi in
theorem multiple20 (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hem : C.fullTriangles s(u,v) = ∅) : LateRow X i := by
  by_cases hc : 3 ≤ (C.baseTriangles s(u,x)).card
  · exact .many he A hem hc (A.few hc).2 (A.no_base h hi hc) (A.shared h hc)
  have hb : (C.baseTriangles s(u,x)).card = 2 := by have := A.bases; omega
  obtain ⟨hf,hg,hgf⟩ := A.arms h
  obtain ⟨r,hr⟩ := OneBasic.of_card A.single hg A.short
  obtain ⟨p,B⟩ := hr.basic.primary
  rcases B.other h A.single hg with hp|hp
  case inr => exact .multiple he A hem B hp hb (A.counts h hi).1
  refine .double he A hem B hp hb ?_
  by_contra hn
  obtain ⟨q,H⟩ := base_triangles_nonempty (nonempty_iff_ne_empty.mpr hn)
  obtain ⟨a,b,ha,hb',hne⟩ := C.two_base h A.single hg A.bases
  have hq : C.BaseKey s(u,x) q := by
    rcases C.base_pair_limit h hi A.single hf hg hgf.symm H ha hb' hne with rfl|rfl <;>
      assumption
  have hrq : r ≠ q := by
    rintro rfl
    exact C.basic_not_base h A.single hg hr.basic hq
  obtain ⟨S,hS,_,hs⟩ := C.base_loose_single h A.single hf hg hgf.symm H B.partner
    (.inl ⟨B.outer,rfl⟩ : C.Tag r r) B.triangle hrq
  exact hp.off_single hS hs

include h hi in
theorem third20 (A : C.ThirdGrowth (X.entry i) e f g r)
    (J : C.SideBase (X.entry i) e g p d t) (ho : t ∉ extended G F)
    (he : C.fullTriangles g = {{g,p,t}}) : LateRow X i := by
  by_cases ht : t = r
  case neg =>
    exact .different A J ho ht he (A.different h (.inr (J.exterior ho).2) ht).2.2
      (fun K => A.different_plan h hi J ho ht K)
  subst t
  by_cases hg : C.fullTriangles f ⊆ C.basicTriangles f
  case neg =>
    obtain ⟨T,h₁,h₂⟩ := not_subset.mp hg
    obtain ⟨b,l,t,B,_⟩ := A.actual_short (mem_sdiff.mpr ⟨h₁,h₂⟩)
    obtain ⟨_,hB,hp,hf,_⟩ := A.shared_lists h hi J B
    exact .shared A J B he hB hp hf (fun K => A.shared_plan h hi J B K)
  obtain ⟨a,H⟩ := A.basic.primary
  rcases H.other h A.single A.second with hw|hs
  case inr =>
    exact .prime ⟨Draft19.exteriorClient h (A.common_rule h H hs hg J) A.fg.symm,hs⟩
  obtain ⟨j,hb,ha,hoff⟩ := hw
  have hc : C.Giant (X.entry i) e f g a r j := by
    have hs : X.entry i = {e,f,g} := by
      refine Subset.antisymm ?_ (insert_subset A.first (insert_subset A.second
        (singleton_subset_iff.mpr A.last)))
      intro m hm
      rw [mem_insert,mem_insert,mem_singleton]
      exact A.location h hm
    exact ⟨A.single,hs,hb,ha,hoff,H.outer,H.triangle,A.unique,A.empty,
      .inr (J.exterior ho).2,fun _ hk => A.same_key h (.inr hk) (.inr (J.exterior ho).2)⟩
  refine .spoke (e := e) ⟨f,g,r,a,j,g,p,d,r,hc,J,ho,.inr ⟨rfl,rfl⟩,?_⟩
  intro m hu hne T hT
  rcases (A.location h hu).resolve_left hne with rfl|rfl
  · exact .inl (A.short_basic H (hg hT))
  exact .inr (mem_singleton.mp (he ▸ hT))

include h hi in
theorem remaining20 (hm : i ∈ late X) : LateRow X i := by
  cases list20 X h hi hm with
  | ordinary H => exact (no_ordinary20 X hm H).elim
  | fan he Z =>
    apply LateRow.paired
    rw [he]
    exact .fan Z
  | three H => exact triple20 X h hm H
  | two H =>
    by_cases hp : C.DuoPrime (X.entry i)
    · exact .prime (hp.client_partner h)
    exact .duo (mem_filter.mpr ⟨(mem_sdiff.mp hm).1,⟨_,_,_,_,_,H⟩,hp⟩)
  | third A J ho he => exact third20 X h hi A J ho he
  | multiple he A hem => exact multiple20 X h hi he A hem
  | short A hem hc B hp => exact short20 X h hm A hem hc B hp

end
end Tuza.ColorPlan.RegularIndex.Draft14
