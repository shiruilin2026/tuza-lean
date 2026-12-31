import Tuza.ShortLedger
import Tuza.FanPartition
import Tuza.PairedCases
import Tuza.OverlapGuard
import Tuza.PriorityPL

/-! # Neighbors of the two-book fans Y (§14)
The exclusions only use the two spokes unless the length is explicit. -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


namespace SpokeFan
variable (A : C.SpokeFan o x y u i j)
include A

theorem primaryLeft : C.Primary s(o,x) s(x,u) s(o,u) :=
  ⟨A.contact,A.spoke.nonbase,A.outer⟩

theorem through (J : C.PriorityJoin (tri o x y) T s(x,y) f t) :
    C.FanJoin o x y u i j T f t := ⟨A,J.right,J.second,J.outer,J.contact⟩

include h

theorem no_base_long (k) : ¬C.BaseKey s(x,y) k := by
  rintro ⟨b,d,t,hc,hk,hr,ht⟩
  have hn := A.distinct h.feasible
  simp at hn
  have he := C.base_spoke_class h A.single (by simp [tri] : s(x,y) ∈ _)
    (by simp [tri] : s(o,x) ∈ _) (by rw [ne_eq,Sym2.eq_iff]; grind only) ht A.contact
    rfl rfl hc hr hk A.primaryLeft.tag (mem_sdiff.mp A.primaryLeft.partner).1 A.offLeft
  subst k
  exact (A.red_ne ht) (C.exterior_tag hk A.outer).symm

theorem single_on_long (ht : T ∈ C.basicTriangles s(x,y)) :
    ∃ U g t, C.PriorityJoin (tri o x y) U s(x,y) g t ∧ T = {s(x,y),g,t} := by
  obtain ⟨ht,b,hb,t,hout,rfl⟩ := C.mem_basicTriangles.mp ht
  have H : C.Primary s(x,y) b t := ⟨ht,hb,hout⟩
  obtain ⟨U,hU,hu,hnt⟩ := (H.other h A.single (by simp [tri])).resolve_left
    (fun hm => A.no_long_spoke h hm hout ht)
  obtain ⟨p,hp,hm⟩ := not_disjoint_iff.mp hnt
  rw [mem_insert,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact False.elim (hu (singleton_injective (h.feasible.owner hU A.single
      (by simpa using hm) (by simp [tri]))))
  · exact ⟨_,_,_,⟨A.single,hU,by simp [tri],hm,hout,ht⟩,rfl⟩
  exact False.elim (hout (mem_union_left _ (IsFeasible.single_sub hU hm)))

theorem short_distinct :
    ({s(o,x),s(x,u),s(o,u)} : Finset _) ≠ {s(o,y),s(y,u),s(o,u)} := by
  have hn := A.distinct h.feasible
  simp at hn
  exact A.primaryLeft.red_diff h A.flip.primaryLeft A.single (by simp [tri])
    (tip_edge _ _ _) (by rw [ne_eq,Sym2.eq_iff]; grind only)

theorem no_guard (L : C.FanLengths o x y u) (hi : C.DistinctInputs)
    (J : C.PriorityJoin (tri o x y) T s(x,y) f t) :
    ¬ C.Dispensable T {s(x,y),f,t} :=
  A.indispensable (J.common h.feasible) h hi J.outer (C.basic_tips_two (by have := L.long; omega))

end SpokeFan

theorem PriorityBC.fan_priority (A : C.PriorityBC S f) : C.FanPriority S f := by
  obtain ⟨e,he,hne,r,t,hr,ht,hnt⟩ := A.options
  exact .double he hne ⟨r,t,hr.2,ht.2,hnt⟩

namespace FanJoin
variable (J : C.FanJoin o x y u i j T f t) (hne : i ≠ j)
include J h hne

theorem no_off_addition (he : e ∈ T) (hef : e ≠ f) (L : C.ExteriorOption e l) :
    l = t := J.priority_base h hne he hef L.2

theorem no_two_off (he : e ∈ T) (hef : e ≠ f) (D : Two (C.BaseKey e)) : False :=
  J.no_priority h hne (.double he hef D)

/-- This excludes both U and U₂, including any added marked base. -/
theorem no_short_base {I} (A : C.ShortSpoke T f e a r I) (he : b ∈ T)
    (hbf : b ≠ f) (hk : C.BaseKey b k) : False :=
  J.no_priority h hne (.mixed he A.second hbf A.diff.symm hk A.ordinary A.outer A.triangle)

/-- Form of M before the construction of payment pairs. -/
theorem no_paired_long (A : C.ThreeLists T f e g r r)
    (hs : ∃ p, C.Primary e p r ∧ C.OrdinarySpoke p) : False := by
  obtain ⟨p,D,hp⟩ := hs
  have hr := J.priority_spoke h hne A.first A.ef.symm hp D.outer D.triangle
  subst r
  exact A.no_long_key h (BasicKey.any ⟨J.exterior,s(x,y),
    C.single_nonbase h.feasible J.fan.single (by simp [tri]),by rw [insert_comm]; exact J.contact⟩)

theorem no_M (A : C.ThreeLists T f e g r r) (D : C.Primary e p r)
    (E : C.Primary g q r) (hs : C.OrdinarySpoke p ∨ C.OrdinarySpoke q) : False := by
  rcases hs with hp|hq
  · exact J.no_paired_long h hne A ⟨_,D,hp⟩
  exact J.no_paired_long h hne A.flip ⟨_,E,hq⟩

theorem no_priorities (hc : C.PriorityBC T f ∨ C.PriorityP T f ∨
    (∃ e r, C.PriorityL T f e r) ∨ (∃ e m a r i, C.Giant T f e m a r i)) : False := by
  refine J.no_priority h hne ?_
  rcases hc with B|B|⟨_,_,B⟩|⟨_,_,_,_,_,B⟩
  · exact B.fan_priority
  · exact B.priority
  · exact B.priority
  exact B.priority h.feasible

theorem long_obligation {I} (A : C.ShortSpoke T f e a r I) :
    r = t ∧ {s(x,y),f,t} ∈ C.longObligations f r := by
  obtain ⟨hr,ht⟩ := A.fan_obligation h J hne
  exact ⟨hr,mem_union_left _ ht⟩

theorem no_K_referral {D} (L : C.KLabels D) (M : ShortGrouping D L.red L.spoke)
    {pre π coin} (H : L.referral M pre π coin T {s(x,y),f,t} f) : False := by
  obtain ⟨_,rfl,_,⟨_,_,A,_⟩,hn,_⟩ := H
  exact hn (J.long_obligation h hne A.toShortSpoke).2

end FanJoin
end
end Tuza.ColorPlan
