import Tuza.GiantTarget

/-! # Reading the giant lemma directly from the contact lists

The unique basic contact at g must have a spoke if it has no single
partner. Lemma 4.1 forces every added base at m to use that same red.
-/

namespace Tuza.ColorPlan.Giant
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Finset (Sym2 V)}
    {f g m w r e a t d : Sym2 V} {P : PageGroup (Sym2 V)}
    (A : C.Giant S f g m w r P) (h : IsOptimal (triangles G) F)
include h

theorem of_lists (hs : {S} ∈ F) (hface : S = {f,g,m})
    (huniq : (C.basicTriangles g).card = 1) (hempty : C.basicTriangles m = ∅)
    (ht : T ∈ C.basicTriangles g) (hn : ¬ SinglePartner F S T)
    (hadd : (C.baseTriangles g).Nonempty ∨ (C.baseTriangles m).Nonempty) :
    ∃ w r P, C.Giant S f g m w r P ∧ T = {g,w,r} := by
  have hg : g ∈ S := by simp [hface]
  have hm : m ∈ S := by simp [hface]
  have hmg : m ≠ g := by
    rintro rfl
    rw [hempty] at ht
    exact notMem_empty _ ht
  obtain ⟨hT,w,hw,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  have hwo := (mem_sdiff.mp hw).1
  obtain ⟨P,hP,hwP⟩ := mem_biUnion.mp hwo
  have hPF := (mem_sdiff.mp hP).1
  have hbook : P ∈ books (F \ C.B) := by
    rcases h.feasible.valid _ hPF with ⟨Q,_,rfl⟩|⟨Q,_,U,_,hne,_,rfl⟩
    · rw [support_singleton] at hwP
      exact False.elim (hn ⟨Q,hPF,fun hh => C.tagged_partner_out h.feasible hs hg hT
        (a := r) (.inl ⟨hr,rfl⟩) (hh ▸ hwP),not_disjoint_iff.mpr ⟨w,by simp,hwP⟩⟩)
    exact mem_filter.mpr ⟨hP,card_pair hne⟩
  have hoff : w ∉ core (F \ C.B) := by
    intro hc
    obtain ⟨j,hj,hwj⟩ := mem_biUnion.mp hc
    obtain rfl := h.feasible.owner (mem_sdiff.mp hj).1 hPF (fixed_subset _ hwj) hwP
    exact (mem_sdiff.mp hw).2 (mem_biUnion.mpr ⟨_,hbook,hwj⟩)
  have shares (k) (hk : C.BaseKey m k) : k = r := by
    obtain ⟨a,d,t,hc,htag,ht,hu⟩ := hk
    exact C.base_spoke_class h hs hm hg hmg hu hT rfl rfl hc ht htag
      (.inl ⟨hr,rfl⟩) hwo hoff
  have base {e} (he : (C.baseTriangles e).Nonempty) : ∃ k, C.BaseKey e k := by
    obtain ⟨U,hU⟩ := he
    obtain ⟨hu,a,d,t,hc,ht,rfl⟩ := C.mem_baseTriangles.mp hU
    obtain ⟨k,hk⟩ := C.tag_of_red ht
    exact ⟨k,a,d,t,hc,hk,ht,hu⟩
  refine ⟨w,r,P,⟨hs,hface,hbook,hwP,hoff,hr,hT,?_,?_,?_,shares⟩,rfl⟩
  · intro k hk
    rw [← C.card_basicKeys hs hg] at huniq
    exact card_le_one.mp huniq.le _ (C.mem_basicKeys.mpr hk) _
      (C.mem_basicKeys.mpr ⟨hr,w,hw,hT⟩)
  · rintro k ⟨hk,a,ha,hu⟩
    have hmem := C.mem_basicTriangles.mpr ⟨hu,a,ha,k,hk,rfl⟩
    rw [hempty] at hmem
    exact notMem_empty _ hmem
  · rcases hadd with hg|hm
    · exact .inl (base hg)
    obtain ⟨k,hk⟩ := base hm
    exact .inr (shares k hk ▸ hk)

include A

theorem single_partner (ht : T ∈ C.basicTriangles f) : SinglePartner F S T := by
  obtain ⟨hu,a,ha,t,hout,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨Q,hQ,hne,haQ⟩ := A.giant h ha hout hu
  exact ⟨Q,hQ,hne,not_disjoint_iff.mpr ⟨a,by simp,haQ⟩⟩

theorem book_intersection :
    ∃ x, x ∈ g ∧ x ∈ w ∧ ∀ z, OnGroup P z ∧ OnGroup {S} z ↔ z = x := by
  obtain ⟨x,hx,hxw⟩ := common_vertex_in_triangle A.triangle
    (by simp : g ∈ _) (by simp : w ∈ _)
  refine ⟨_,hx,hxw,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨hP,hS⟩
    obtain ⟨hz,hzw⟩ := A.book_meets h hP hS
    by_contra hn
    have heq : g = w := Sym2.eq_of_ne_mem hn hz hx hzw hxw
    exact C.tagged_partner_out h.feasible A.single A.second A.triangle A.tag (heq ▸ A.second)
  · rintro rfl
    exact ⟨⟨_,A.spoke,hxw⟩,⟨_,by simpa using A.second,hx⟩⟩

end Tuza.ColorPlan.Giant
