import Tuza.UnsharedTransfer

/-! # The remaining outside opponents, classified independently of their price -/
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

structure UOutside (j : Fin (singleCount F)) : Prop where
  scarce : X.entry j ∉ C.scarceSites
  independent : ¬ C.IndependentList (X.entry j)
  fan : ¬ ∃ e, C.AtY (X.entry j) e
  book : X.NotShortBook j

theorem u_outside (hj : j ∈ X.further) (hd : X.entry j ∉ X.paidSitesAll) : X.UOutside j := by
  have hm : X.entry j ∉ X.mainGroup := fun he => hd (mem_union_left _ he)
  have hn := hm
  rw [X.main_eq,mem_union,not_or] at hn
  have hY : X.entry j ∉ X.chosenY := fun hh => hn.1 (mem_union_left _ hh)
  have hK : X.entry j ∉ X.chosenK := fun hh => hn.1 (mem_union_right _ hh)
  refine ⟨hn.2,?_,?_,?_⟩
  · intro hL
    exact hd (mem_union_right _ (mem_filter.mpr
      ⟨mem_image_of_mem _ (show j ∈ X.outsiders X.mainGroup from mem_filter.mpr ⟨hj,hm⟩),hL⟩))
  · exact fun he => hY (mem_filter.mpr ⟨mem_image_of_mem _ hj,he⟩)
  exact fun he => hK (mem_filter.mpr ⟨mem_image_of_mem _ hj,hY,he⟩)

include h hi

theorem u_outer_cases (hu : i ∈ X.unsettled) (H : X.UOutside i)
    (ho : ¬ C.Overlapping (X.entry i)) : C.OuterCase (X.entry i) := by
  rcases X.weak_or_fan hu with W|⟨o,x,y,u,he,A⟩
  case inr =>
    rcases A.cases_YZ h hi with ⟨P,Q,B,hne⟩|⟨hx,hy⟩
    · exact False.elim (H.fan ⟨_,o,x,y,u,P,Q,he,rfl,A.lengths,B,hne⟩)
    exact .fan he ⟨A,hx,hy⟩
  obtain ⟨a,x,y,he,D⟩ := W.ordered h
  have hl := D.long
  have hh := D.short
  by_cases hm : C.basicSize s(a,x) = 0
  · obtain ⟨_,_,_,A,_⟩ := D.scarce_cases h hi hm
    exact False.elim (H.scarce (he.symm ▸ A.in_table h D.weak))
  by_cases hL : 2 ≤ C.basicSize s(x,y)
  case neg => exact he.symm ▸ D.outer_small h (by omega) (by omega)
  by_cases hw : 2 ≤ C.basicSize s(a,x) ∨ 1 ≤ C.basicSize s(a,y)
  · have hq := D.outer_actual h hi hL hw
    rw [← he] at hq
    exact .ordinary (hq.resolve_left ho)
  exact he.symm ▸ D.outer_short h hL (by omega) (by omega)

omit hi in
theorem multiple_opponent {u v x : V} (he : X.entry j = tri u v x) (B : C.MultipleLengths u v x)
    (J : C.PriorityJoin (X.entry i) (X.entry j) f l k) (hn : ¬ X.AddedReceiver j l k)
    (hK : X.NotShortBook j) :
    ∃ a r, C.Primary s(u,x) a r ∧ (SinglePartner F (X.entry j) {s(u,x),a,r} ∨
      (C.OrdinarySpoke a ∧ l = s(v,x) ∧ r = k ∧ C.MarkedAdditions (X.entry j) l)) := by
  have hs : {tri v x u} ∈ F := tri_rotate u v x ▸ B.single
  have hg : (C.basicTriangles s(x,u)).card = 1 := by rw [Sym2.eq_swap];exact B.short
  have hm : C.basicTriangles s(v,u) = ∅ := by rw [Sym2.eq_swap];exact B.gap
  obtain ⟨r,A⟩ := ThirdGrowth.of_lengths h hs B.long hg hm B.weak
  rw [← tri_rotate u v x,← he,Sym2.eq_swap (a := x) (b := u)] at A
  obtain ⟨a,H⟩ := A.basic.primary
  refine ⟨_,_,H,?_⟩
  rcases H.other h A.single A.second with ha|ha
  · obtain ⟨hl,hr,hp,_⟩ := X.blocked_spoke h J hn hK A H ha
    exact .inr ⟨ha,hl.symm,hr,hl ▸ hp⟩
  exact .inl ha

inductive UOpposite (X : C.RegularIndex) (j : Fin (singleCount F)) (l k : Sym2 V) : Prop where
  | special : X.entry j ∈ C.specialSingles → UOpposite X j l k
  | latent : j ∈ X.latentSites → UOpposite X j l k
  | common : C.Overlapping (X.entry j) → UOpposite X j l k
  | ordinary : C.OuterDesignations (X.entry j) → UOpposite X j l k
  | fan {o x y u : V} : X.entry j = tri o x y → C.ClassZ o x y u → UOpposite X j l k
  | fifth {e f g r t : Sym2 V} : C.TripleOne (X.entry j) e f g r t → C.BaseKey f t →
      (C.baseTriangles e).Nonempty → UOpposite X j l k
  | two {e f g r t : Sym2 V} : C.ShortDuo (X.entry j) e f g r t → UOpposite X j l k
  | third {e f g r p d t a : Sym2 V} : C.ThirdGrowth (X.entry j) e f g r →
      C.SideBase (X.entry j) e g p d t → t ∉ extended G F → C.fullTriangles g = {{g,p,t}} →
      C.Primary f a r → SinglePartner F (X.entry j) {f,a,r} → UOpposite X j l k
  | multiple {u v x : V} {a r : Sym2 V} : X.entry j = tri u v x → C.MultipleLengths u v x →
      C.fullTriangles s(u,v) = ∅ → C.Primary s(u,x) a r →
      (SinglePartner F (X.entry j) {s(u,x),a,r} ∨
        (C.OrdinarySpoke a ∧ l = s(v,x) ∧ r = k ∧ C.MarkedAdditions (X.entry j) l)) →
      UOpposite X j l k
  | short {e f g r a : Sym2 V} : C.ThirdGrowth (X.entry j) e f g r → C.fullTriangles g = ∅ →
      (C.baseTriangles f).card ≤ 1 → C.Primary f a r →
      SinglePartner F (X.entry j) {f,a,r} → UOpposite X j l k

theorem u_opposite (hj : j ∈ X.further) (H : X.UOutside j)
    (J : C.PriorityJoin (X.entry i) (X.entry j) f l k) (hn : ¬ X.AddedReceiver j l k) :
    UOpposite X j l k := by
  by_cases hs : X.entry j ∈ C.specialSingles
  · exact .special hs
  by_cases hl : j ∈ X.latentSites
  · exact .latent hl
  by_cases ho : C.Overlapping (X.entry j)
  · exact .common ho
  cases X.u_outer_cases h hi (mem_filter.mpr ⟨hj,hs,hl⟩) H ho with
  | ordinary B => exact .ordinary B
  | fan he A => exact .fan he A
  | three A =>
    rcases A.outer_reduce h H.independent with B|⟨B|B,hx⟩
    · exact .ordinary B
    · exact .fifth A B hx
    exact .fifth A.swap B hx
  | two A => exact .two A
  | third A B h₁ h₂ =>
    obtain ⟨a,U⟩ := A.basic.primary
    exact .third A B h₁ h₂ U (X.third_opponent h J hn H.book A (.inl (by rw [h₂];simp)) _ U)
  | multiple he A h₁ =>
    obtain ⟨_,_,B,hb⟩ := X.multiple_opponent h he A J hn H.book
    exact .multiple he A h₁ B hb
  | short A h₁ h₂ B _ =>
    exact .short A h₁ h₂ B (X.third_opponent h J hn H.book A (.inr h₂) _ B)

end
end Tuza.ColorPlan.RegularIndex
