import Tuza.BaseGuardPair

/-! # Consequences of the base guard for one and several additions -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {f g e r p t m k : Sym2 V} {P : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (W : C.CommonContact S T f g t)
include W h hinj

/-- A dispensable incidence on the short demand with at least
two additions excludes every exterior base on another demand. -/
theorem CommonContact.guard_multiple (ht : t ∉ extended G F)
    (hd : C.Dispensable T {f,g,t}) (he : e ∈ S) (hef : e ≠ f)
    (hm : 2 ≤ (C.baseTriangles f).card) : C.exteriorBases e = ∅ := by
  rw [← card_eq_zero,← card_exteriorOptions W.first he,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro r hr
  have A := mem_exteriorOptions.mp hr
  obtain ⟨p,l,U⟩ := A.side he hef
  have htwo := C.two_base h W.first W.left hm
  have H : C.ExteriorOption f r := by
    obtain ⟨a,b,ha,hb,hab⟩ := htwo
    rcases C.base_pair_limit h hinj W.first he W.left hef A.2 ha hb hab with h₁|h₁
    · exact ⟨A.1,h₁.symm ▸ ha⟩
    exact ⟨A.1,h₁.symm ▸ hb⟩
  obtain ⟨a,⟨q,k,s,hq,htag,hs,htri⟩,ha⟩ := htwo.avoid r
  have hpair := C.two_base_contacts h hinj W.first he W.left hef U.triangle htri
    rfl rfl U.call hq U.red hs (.inl ⟨A.1,rfl⟩) htag ha.symm
  exact W.guard_pair h hinj ht hd U H hpair hq

/-- At the short spoke, the only geometrically possible exterior
red is already used by the basic contact. -/
theorem ShortSpoke.guard_addition (A : C.ShortSpoke S f e p r P)
    (ht : t ∉ extended G F) (hd : C.Dispensable T {f,g,t})
    (hempty : ∀ a ∈ S, a ≠ f → a ≠ e → C.basicTriangles a = ∅)
    (B : C.ExteriorOption e k) : False := by
  obtain rfl := A.guard_red W h hinj ht hd hempty
  have L := W.join ht
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := L.shape h.feasible
  rw [← book_sides] at hd
  obtain ⟨_,_,_,_,_,_,M⟩ := GuardLink.certificate L h hinj hd
  obtain ⟨a,d,U⟩ := B.side A.second A.diff.symm
  have he : e = s(v,x) := by
    rcases U.contact.side with rfl|he
    · obtain ⟨z,hz,hz'⟩ := common_vertex_in_triangle A.triangle
        (by simp : s(u,x) ∈ _) (by simp : s(v,w) ∈ _)
      rw [Sym2.mem_iff] at hz hz'
      simp at hn
      grind only
    exact he
  subst e
  have hE : C.basicTriangles s(u,x) = ∅ := by
    apply hempty _ (tip_edge u v x)
    all_goals simp at hn; rw [ne_eq,Sym2.eq_iff]; grind only
  obtain rfl := M.outer_only h hinj L hn U B.1 hE
  exact C.basic_not_base h A.single A.second ⟨A.outer,p,A.ordinary.nonbase,A.triangle⟩ B.2

/-- In the U and U₂ cases any exterior addition away from the long
demand rules out a dispensable opposite incidence. -/
theorem Giant.guard_addition (A : C.Giant S f e m p r P)
    (ht : t ∉ extended G F) (hd : C.Dispensable T {f,g,t})
    (hk : k ∈ S) (hkf : k ≠ f) {a} (B : C.ExteriorOption k a) : False := by
  have D : C.ShortSpoke S f e p r P :=
    ⟨A.single,A.first,A.second,(A.distinct h.feasible).1,A.book,A.spoke,A.off,
      A.outer,A.triangle,A.unique⟩
  have hempty : ∀ b ∈ S, b ≠ f → b ≠ e → C.basicTriangles b = ∅ := by
    intro b hb hbf hbe
    rw [A.face,mem_insert,mem_insert,mem_singleton] at hb
    obtain rfl := (hb.resolve_left hbf).resolve_left hbe
    apply eq_empty_of_forall_notMem
    intro X hx
    obtain ⟨hx,q,hq,s,hs,rfl⟩ := C.mem_basicTriangles.mp hx
    exact A.empty _ ⟨hs,q,hq,hx⟩
  rw [A.face,mem_insert,mem_insert,mem_singleton] at hk
  rcases hk.resolve_left hkf with rfl|rfl
  · exact D.guard_addition h hinj W ht hd hempty B
  obtain rfl := A.shares _ B.2
  obtain rfl := D.guard_red W h hinj ht hd hempty
  obtain ⟨b,d,U⟩ := B.side A.last (A.distinct h.feasible).2.1.symm
  have L := W.join ht
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := L.shape h.feasible
  have he : e = s(v,x) := by
    have h₁ := A.second
    have h₂ := (A.distinct h.feasible).1
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at h₁
    rcases h₁.resolve_left h₂.symm with rfl|h₁
    · obtain ⟨z,hz,hz'⟩ := common_vertex_in_triangle A.triangle
        (by simp : s(u,x) ∈ _) (by simp : s(v,w) ∈ _)
      rw [Sym2.mem_iff] at hz hz'
      simp at hn
      grind only
    exact h₁
  exact (A.distinct h.feasible).2.2 (he.trans (U.join_red hn).1.symm)

end Tuza.ColorPlan
