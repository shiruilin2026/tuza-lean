import Tuza.RegularTotal
import Tuza.Scaffold

/-! # Only one book tip needs testing on heads

Mark contacts are already paid under the full block rule. This holds
also for a regular site with no surviving deterministic choices.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {x y z d : V} {i j : PageGroup (Sym2 V)} {A T : Finset (Sym2 V)}

theorem BookRows.one_or_marked (L : C.BookRows x y z d i j)
    (h : IsOptimal (triangles G) F) : C.OneBook s(x,z) ∨ C.MarkedOnly s(x,z) := by
  by_cases ht : ∃ T, T ∈ C.baseTriangles s(x,z)
  · exact .inl fun _ _ hu hv => L.at_most_one_of_base h ht.choose_spec _ _ (.inl hu) (.inl hv)
  by_cases hs : C.HasBasicSpoke s(x,z)
  · by_cases hb : C.HasBasicSpoke s(y,z)
    · obtain ⟨_,_,_,_,he,_⟩ := L.type_two h (by simp [spokeType,hs,hb])
      exact .inl fun _ _ hu hv => ((he _).mp hu).trans ((he _).mp hv).symm
    obtain ⟨⟨_,_,he,_⟩,_⟩ := L.type_one_left h hs hb
    exact .inl fun _ _ hu hv => ((he _).mp hu).trans ((he _).mp hv).symm
  cases L.risk_marked h hs (fun T hu => ht ⟨T,hu⟩) with
  | marked hm _ => exact .inr hm

theorem RegularIndex.one_or_marked (X : C.RegularIndex) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs) {s : X.sites} (he : e ∈ X.demands s) :
    C.OneBook e ∨ C.MarkedOnly e := by
  obtain ⟨_,L⟩ := (X.site s).exists_regular h hi
  obtain ⟨x,y,d,i,j,hxy,_,B⟩ := L.choice
  have hm : s(x,y) ∈ X.single s := hxy ▸ L.unused
  have hs := (h.feasible.valid _ L.single).subset (mem_singleton_self _)
  obtain ⟨a,b,c,_,_,_,ht⟩ := (mem_triangles G).mp hs
  change X.single s = _ at ht
  rw [ht] at hm
  obtain ⟨z,hz⟩ := page_form hm
  obtain ⟨hn,he⟩ := mem_erase.mp he
  change C.Regular (X.single s) (X.edge s) _ at L
  rw [ht,hz,hxy] at L
  rw [ht,hz,book_sides,mem_insert,mem_insert,mem_singleton] at he
  rw [hxy] at hn
  rcases he.resolve_left hn with rfl|rfl
  · exact (L.book_rows h B).one_or_marked h
  exact (L.book_rows h B).swap.one_or_marked h

namespace BlockKit
variable (K : C.BlockKit) (h : IsFeasible (triangles G) F)
    (σ : C.B → Fin 3) {c : V → Bool}

theorem head_buy (hr : r ∈ K.buy true σ c) :
    Cut.same c r = true ∧ r ∈ extended G F := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
  have hsel : r ∈ Cut.select G c (C.zone i.val) true := by
    simpa [Block.buy,Block.allEdges,K.edges] using hi
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hsel
  have hm := (Cut.mem_prune.mp h₁).1
  rw [zone,ite_eq_left i.property] at hm
  exact ⟨h₂,C.block_subset_extended i.property hm⟩

include h

theorem head_skip (H : C.Tests e A) (D : C.OneBook e ∨ C.MarkedOnly e) :
    ∃ B, C.Tests e B ∧ B.card ≤ A.card + 1 ∧ ∀ c, K.skip true e A σ c ↔ Pass e B c := by
  by_cases ht : ∃ f r, f ∈ C.blue ∧ r ∉ extended G F ∧ C.BookContact e {e,f,r}
  · obtain ⟨f,r,hf,hr,hb⟩ := ht
    have htri := ((book_contact_iff h).mp hb).1
    have ho := D.resolve_right (by
      intro Hm
      obtain ⟨_,g,q,hg,hq,heq⟩ := Hm _ hb
      have hm : r ∈ ({e,g,q} : Finset _) := by rw [← heq]; simp
      have hnm : r ≠ g := fun he => C.red_out h (r := g) (.inl (he ▸ hr)) (mem_sdiff.mp hg.blue).1
      have hne : r ≠ e := by
        have hc := triangles_triple G _ htri
        intro he
        subst r
        rw [insert_comm,insert_eq_of_mem (mem_singleton_self e)] at hc
        have := card_insert_le f ({e} : Finset _)
        simp only [card_singleton] at this
        omega
      rw [mem_insert,mem_insert,mem_singleton] at hm
      obtain rfl := (hm.resolve_left hne).resolve_left hnm
      obtain ⟨b,hi,hm⟩ := C.inBlock _ hq
      exact hr (C.block_subset_extended hi hm))
    refine ⟨insert f A,H.insert ⟨hf,r,.inl hr,htri⟩,card_insert_le _ _,fun c => ?_⟩
    rw [Pass.insert_iff]
    constructor
    · intro hp
      refine ⟨hp.1,?_⟩
      obtain ⟨g,hg,hh⟩ := hp.2 _ hb
      rw [mem_insert,mem_insert,mem_singleton] at hg
      have hx : Cut.same c g = true := hh.elim (fun hl => hl.2) (fun hl => (K.head_buy σ hl).1)
      rcases hg with rfl|rfl|rfl
      · exact (Bool.false_ne_true (hp.1.1.symm.trans hx)).elim
      · exact hx
      exact (hh.elim (fun hl => C.red_out h (.inl hr) (mem_sdiff.mp hl.1).1)
        (fun hl => hr (K.head_buy σ hl).2)).elim
    rintro ⟨hp,hf'⟩
    exact ⟨hp,fun U hu => ⟨f,by rw [ho U _ hu hb]; simp,.inl ⟨hf,hf'⟩⟩⟩
  refine ⟨A,H,Nat.le_succ _,fun c => ⟨fun hp => hp.1,fun hp => ⟨hp,?_⟩⟩⟩
  intro U hu
  obtain ⟨htri,f,hf,r,hr,rfl,_⟩ := (book_contact_iff h).mp hu
  have hm := hr.resolve_left (fun hv => ht ⟨_,_,hf,hv,hu⟩)
  cases hx : Cut.same c f
  · exact ⟨_,by simp,.inr (K.paid_head h σ hm (Trial.red_same htri hp.1 hx))⟩
  exact ⟨_,by simp,.inl ⟨hf,hx⟩⟩

end BlockKit
end
end Tuza.ColorPlan
