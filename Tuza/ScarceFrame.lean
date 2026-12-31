import Tuza.ThirdDispensable
import Tuza.OptionConclusion
import Tuza.TicketNames

/-! # The three demands with at most one nonempty basic list (§20)

The three entries keep their labels throughout the argument. The
distinguished entry is allowed to have an empty basic list as well.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


structure Scarce (C : ColorPlan G F) (S : Finset (Sym2 V)) (f g m : Sym2 V) : Prop where
  single : {S} ∈ F
  first : f ∈ S
  second : g ∈ S
  last : m ∈ S
  fg : f ≠ g
  fm : f ≠ m
  gm : g ≠ m
  blank : C.NoBasicOff S f

structure SplitBases (C : ColorPlan G F) (S : Finset (Sym2 V))
    (f g m k l : Sym2 V) : Prop extends C.Scarce S f g m where
  left : C.BaseKey g k
  right : C.BaseKey m l
  diff : k ≠ l

namespace Scarce
variable (A : C.Scarce S f g m)
include A

theorem swap : C.Scarce S f m g :=
  ⟨A.single,A.first,A.last,A.second,A.fm,A.fg,A.gm.symm,A.blank⟩

theorem empty : C.basicTriangles g = ∅ := by
  apply eq_empty_of_forall_notMem
  intro T ht
  obtain ⟨ht,a,ha,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  exact A.blank g A.second A.fg.symm r ⟨hr,a,ha,ht⟩

theorem light {x y z : V} (hc : g = s(x,z)) (hd : C.Calls s(x,y) d)
    (ht : {g,s(x,y),s(y,z)} ∈ triangles G) (hr : s(y,z) ∉ extended G F) :
    C.TicketUse x y z ∧ ¬C.HasBasicSpoke s(x,z) := by
  subst g
  refine ⟨⟨⟨_,hd⟩,⟨_,A.single,A.second⟩,triangle_subset_edges G ht (by simp : s(y,z) ∈ _),hr⟩,?_⟩
  rintro ⟨T,hT⟩
  exact (notMem_empty T) (A.empty ▸ hT.basic)

include h

theorem face : S = {f,g,m} := by
  have hc := triangles_triple G _ ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  exact (eq_of_subset_of_card_le
    (insert_subset A.first (insert_subset A.second (singleton_subset_iff.mpr A.last)))
    (by simp [card_insert_of_notMem,A.fg,A.fm,A.gm,hc])).symm

theorem certify (ht : C.Incidence S T f p) (hw : C.Incidence S W g q)
    (hu : C.Incidence S U m k) (hpq : p ≠ q) (hpk : p ≠ k) (hqk : q ≠ k)
    (hs : SinglePartner F S T) : C.Dispensable S T := by
  let κ (i : S) := if i.val = f then p else if i.val = g then q else k
  let P (i : S) := if i.val = f then T else if i.val = g then W else U
  have hc (i : S) : (i.val = f ∧ κ i = p ∧ P i = T) ∨ (i.val = g ∧ κ i = q ∧ P i = W) ∨
      (i.val = m ∧ κ i = k ∧ P i = U) := by
    have hb : i.val ∈ ({f,g,m} : Finset _) := by rw [← A.face h]; exact i.property
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with hb|hb|hb <;> simp [κ,P,hb,A.fg.symm,A.fm.symm,A.gm.symm]
  refine ⟨hs,P,κ,⟨?_,?_⟩,⟨f,A.first⟩,by simp [P]⟩
  · intro i j hij
    apply Subtype.ext
    have hi := hc i
    have hj := hc j
    grind only
  intro i
  rcases hc i with ⟨hi,hk,hh⟩|⟨hi,hk,hh⟩|⟨hi,hk,hh⟩ <;> rw [hi,hk,hh] <;> assumption

include hi

/-- Any dispensable incidence on the distinguished demand forces
two differently tagged base contacts on the other demands. -/
theorem certificate (I : C.Incidence S T f p) (hd : C.Dispensable S T) :
    ∃ k l, C.SplitBases S f g m k l ∧ p ≠ k ∧ p ≠ l := by
  obtain ⟨hs,P,κ,hp,i,rfl⟩ := hd
  obtain ⟨a,_,r,hr,ht,heq⟩ := I.2.2.2.2
  have hd := (hp.2 i).demand_mem
  rw [heq,mem_insert,mem_insert,mem_singleton] at hd
  have hif : i.val = f := hd.resolve_right (by
    rintro (he|he)
    · exact C.tagged_partner_out h.feasible A.single A.first (heq ▸ I.1) ht (he ▸ i.property)
    exact C.red_out h.feasible hr (IsFeasible.single_sub (C.single_ordinary A.single)
      (he ▸ i.property)))
  have hkey := C.tag_unique h.feasible ht ((hp.2 i).key_of_red h.feasible
    (by rw [heq]; simp) hr)
  obtain ⟨B,R,D,H⟩ := C.branch_at h A.single hp hi i hs
  have hb (j : S) (hj : j.val ≠ f) : C.BaseKey j.val (κ j) :=
    ⟨_,_,_,H.calls j (fun h => hj (h ▸ hif)),H.tag j,H.red j,H.eq j ▸ (hp.2 j).1⟩
  let u : S := ⟨g,A.second⟩
  let v : S := ⟨m,A.last⟩
  refine ⟨κ u,κ v,⟨A,hb u A.fg.symm,hb v A.fm.symm,
    hp.1.ne (fun hh => A.gm (congrArg Subtype.val hh))⟩,?_,?_⟩
  · rw [hkey]
    exact hp.1.ne (fun hh => A.fg (hif.symm.trans (congrArg Subtype.val hh)))
  rw [hkey]
  exact hp.1.ne (fun hh => A.fm (hif.symm.trans (congrArg Subtype.val hh)))

end Scarce

namespace SplitBases
variable (A : C.SplitBases S f g m k l)
include A

theorem swap : C.SplitBases S f m g l k := ⟨A.toScarce.swap,A.right,A.left,A.diff.symm⟩

include h hi

theorem classes (hp : C.BaseKey g p) : p = k ∨ p = l := by
  by_cases hn : p = k
  · exact .inl hn
  exact .inr ((C.base_pair_limit h hi A.single A.last A.second A.gm.symm A.right A.left hp
    (Ne.symm hn)).resolve_left A.diff.symm).symm

/-- The input of either side is already paired. A base on the
remaining demand would repeat the source from another demand. -/
theorem no_base (hp : C.BaseKey f p) : False := by
  obtain ⟨a,d,r,ha,hr,hr',ht⟩ := A.left
  obtain ⟨b,e,s,hb,hs,hs',hu⟩ := A.right
  obtain ⟨q,u,t,hq,hw,hw',hv⟩ := hp
  have H := C.two_base_contacts h hi A.single A.second A.last A.gm ht hu rfl rfl
    ha hb hr' hs' hr hs A.diff
  by_cases hn : k = p
  · have I := C.two_base_contacts h hi A.single A.last A.first A.fm.symm hu hv rfl rfl
      hb hq hs' hw' hs hw (hn ▸ A.diff.symm)
    obtain rfl := H.symm.unique h.feasible I
    obtain rfl := ha.same_input hq h.feasible hi
    exact A.fg (common_partner_unique h A.single A.first A.second hv ht hw hr).1
  have I := C.two_base_contacts h hi A.single A.second A.first A.fg.symm ht hv rfl rfl
    ha hq hr' hw' hr hw hn
  obtain rfl := H.unique h.feasible I
  obtain rfl := hb.same_input hq h.feasible hi
  exact A.fm (common_partner_unique h A.single A.first A.last hv hu hw hs).1

theorem no_options : C.exteriorOptions f = ∅ :=
  eq_empty_of_forall_notMem fun _ hp => A.no_base h hi (mem_exteriorOptions.mp hp).2

omit hi in
theorem single_partner (ha : a ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (ht : {f,a,p} ∈ triangles G) (hr : p ∉ extended G F) :
    ∃ T, {T} ∈ F ∧ T ≠ S ∧ a ∈ T := by
  by_cases hn : p = k
  · exact C.base_loose_single h A.single A.last A.first A.fm.symm A.right ha
      (.inl ⟨hr,rfl⟩) ht (hn.symm ▸ A.diff)
  exact C.base_loose_single h A.single A.second A.first A.fg.symm A.left ha
    (.inl ⟨hr,rfl⟩) ht hn

end SplitBases

end
end Tuza.ColorPlan

