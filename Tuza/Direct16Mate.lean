import Tuza.Direct16High
import Tuza.MultipleSaving

/-! ## §16. The two contacts A and B sharing the short spoke red -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


include h in
theorem mate16 (D : C.Primary A.short p r) (B : C.Primary A.long q r) :
    A.mates16 = {{A.long,q,r}} := by
  obtain ⟨hf,hg,_⟩ := A.arms h
  have hc : (C.basicKeys A.short).card = 1 := by
    rw [C.card_basicKeys (X.entry_single i) hg]
    exact A.sizes.short
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_filter.mpr ⟨B.basic,r,by simp,D.key⟩,?_⟩
  intro T ht
  obtain ⟨ht,s,hs,ha⟩ := mem_filter.mp ht
  have hsr : s = r := card_le_one.mp hc.le _ (C.mem_basicKeys.mpr ha) _ (C.mem_basicKeys.mpr D.key)
  subst s
  obtain ⟨ht,b,hb,t,ho,rfl⟩ := C.mem_basicTriangles.mp ht
  rw [mem_insert,mem_insert,mem_singleton] at hs
  have hrt : r = t := (hs.resolve_left (ne_of_mem_of_not_mem
      (mem_union_left _ (IsFeasible.single_sub (X.entry_single i) hf)) D.outer).symm).resolve_left
    (ne_of_mem_of_not_mem (mem_union_left _ (in_old_support (mem_sdiff.mp hb).1)) D.outer).symm
  subst t
  exact contact_of_same_red ht B.triangle rfl rfl

theorem many16 (he : A.eligible16) (hs : ¬A.single16) : 3 ≤ (C.baseTriangles A.short).card := by
  have h₂ : 2 ≤ (C.baseTriangles A.short).card := A.sizes.bases
  have hn : (C.baseTriangles A.short).card ≠ 2 := fun h => hs (he h)
  omega

include h in
theorem shared16 (he : A.eligible16) (hs : ¬A.single16) :
    ∃ p q r, C.Primary A.short p r ∧ C.Primary A.long q r ∧ C.OrdinarySpoke p ∧
      A.mates16 = {{A.long,q,r}} := by
  obtain ⟨z,hg,hf⟩ := A.sizes.shared h (A.many16 he hs)
  obtain ⟨p,D⟩ := hg.primary
  obtain ⟨q,B⟩ := hf.primary
  refine ⟨p,q,_,D,B,?_,A.mate16 h D B⟩
  rcases D.other h (X.entry_single i) (A.arms h).2.1 with hsp|hp
  · exact hsp
  apply False.elim
  apply hs
  intro T ht
  exact (D.singleton A.sizes.short ht).symm ▸ hp

def extra16 (c : V → Bool) := ∃ t ∈ C.exteriorOptions A.short, Cut.same c t = true

include h in
theorem extra_local16 (hy : A.y16 ≤ 2) : Cut.Reads 4 A.extra16 := by
  have hE := Cut.Reads.over (C.exteriorOptions A.short) (fun t c => Cut.same c t)
    (fun t _ => Cut.Reads.same t) A.extra16 (by
      intro c d hh
      apply propext
      constructor
      · rintro ⟨t,ht,hx⟩; exact ⟨t,ht,(hh t ht).symm.trans hx⟩
      rintro ⟨t,ht,hx⟩; exact ⟨t,ht,(hh t ht).trans hx⟩)
  rw [card_exteriorOptions (X.entry_single i) (A.arms h).2.1] at hE
  exact hE.mono (Nat.mul_le_mul_right 2 hy)

theorem active_red16 (ht : {e,p,r} ∈ triangles G) {c : V → Bool}
    (he : Cut.same c e = false) : act e p c ↔ Cut.same c r = true := by
  refine ⟨fun ha => Tuza.Requests.red_same ht c ha,fun hr => ⟨he,?_⟩⟩
  obtain ⟨x,y,z,rfl,rfl,rfl,_⟩ := named_contact ht rfl
  simp at hr
  simpa [hr] using he

include h in
theorem save16 (hy : A.y16 = 2) (D : C.Primary A.short p r) (B : C.Primary A.long q r) :
    mass (fun c => act A.short p c ∧ act A.long q c ∧ ¬A.extra16 c) = 1/32 := by
  obtain ⟨hf,hg,hfg⟩ := A.arms h
  have hc : (C.exteriorOptions A.short).card = 2 := by
    rw [card_exteriorOptions (X.entry_single i) hg]
    exact hy
  obtain ⟨s,t,hst,he⟩ := card_eq_two.mp hc
  have hs : C.ExteriorOption A.short s := mem_exteriorOptions.mp (by rw [he]; simp)
  have ht : C.ExteriorOption A.short t := mem_exteriorOptions.mp (by rw [he]; simp)
  obtain ⟨a,_,_,ha⟩ := hs.triangle
  obtain ⟨b,_,_,hb⟩ := ht.triangle
  have hrt : r ≠ t := fun h' => C.basic_not_base h (X.entry_single i) hg (h' ▸ D.key) ht.2
  have hrs : r ≠ s := fun h' => C.basic_not_base h (X.entry_single i) hg (h' ▸ D.key) hs.2
  rw [← two_and_two h (X.entry_single i) hg hf hfg D.triangle B.triangle ha hb D.tag
    (.inl ⟨hs.1,rfl⟩) (.inl ⟨ht.1,rfl⟩) hrs hrt hst]
  congr 1
  ext c
  by_cases ha' : act A.short p c
  · rw [active_red16 ha ha'.1,active_red16 hb ha'.1]
    simp [extra16,he,not_or]
  simp [ha']


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
