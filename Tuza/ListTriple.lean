import Tuza.ListKeys
import Tuza.SameEdgeClass
import Tuza.Requests

/-! # Excluding three distinct classes on the three edges of a single

With no released base, the three tagged edges can be exposed together,
even when some are unmarked block inputs. With one released base and
two plain contacts, the two-base theorem rules out a transversal.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)}
    {e f g a b c r : Sym2 V} (C : ColorPlan G F)

/-- On a single, every nonbase ordinary partner remains eligible once
the tagged edge is exposed. This includes reserves on unmarked inputs. -/
theorem lift_loose (h : IsFeasible (triangles G) H)
    (hs : {S} ∈ F \ C.B) (hsub : F \ C.B ⊆ H)
    (he : e ∈ S) (hf : f ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (hr : r ∉ occupied H) (ht : {e,f,r} ∈ triangles G) :
    BasicInc G H S e r := by
  have hsH := hsub hs
  have hfn : f ∉ S := by
    intro hm
    obtain ⟨x,y,z,rfl,rfl,rfl,hform⟩ := named_contact ht rfl
    have hyz := (tri_distinct (show tri x y z ∈ triangles G by rw [← hform]; exact ht)).2.1
    exact hr (IsFeasible.single_sub hsH (triangle_ends
      ((h.valid _ hsH).subset (mem_singleton_self _)) he hm (by simp) (by simp) hyz))
  obtain ⟨hfo,hfb⟩ := mem_sdiff.mp hf
  obtain ⟨j,hj,hfj⟩ := mem_biUnion.mp hfo
  have hjS : j ≠ {S} := by
    rintro rfl
    exact hfn (by simpa using hfj)
  have hjH : j ∈ H \ {{S}} := mem_sdiff.mpr ⟨hsub hj,by simpa using hjS⟩
  have hfH := support_subset_occupied hjH hfj
  have hnb : f ∉ bases (H \ {{S}}) := by
    intro hm
    obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hm
    obtain ⟨hi,hic⟩ := mem_filter.mp hi
    obtain rfl := h.owner (hsub hj) (mem_sdiff.mp hi).1 hfj (fixed_subset _ hfi)
    exact hfb (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hj,hic⟩,hfi⟩)
  have heo : e ∉ occupied (H \ {{S}}) :=
    disjoint_left.mp (h.disjoint_rest hsH) (by simpa using he)
  have heq (x) (hx : x ∈ ({e,f,r} : Finset (Sym2 V))) (ho : x ∈ occupied (H \ {{S}})) :
      x = f := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|hxf|rfl
    · exact False.elim (heo ho)
    · exact hxf
    · exact False.elim (hr (occupied_mono sdiff_subset ho))
  have ha := h.mono (show H \ {{S}} ⊆ H from sdiff_subset)
  exact ⟨hr,f,occupied_mono sdiff_subset hfH,hfn,ht,(ha.free_or_partner heq hnb).resolve_left
    (not_disjoint_iff.mpr ⟨f,by simp,hfH⟩)⟩

/-- No selection of distinct loose classes is possible on all three edges. -/
theorem no_loose_selection (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    {k : S → Sym2 V} (hk : Function.Injective k) (hc : ∀ i, C.LooseKey i.val (k i)) :
    False := by
  choose f hf r hr ht using hc
  have hri : Function.Injective r := by
    intro i j he
    exact hk (C.tag_unique h.feasible (hr i) (he.symm ▸ hr j))
  let R := univ.image r
  have hcount (b) (hb : b ∈ C.B) : (R ∩ C.zone b).card ≤ 1 := by
    rw [zone,ite_eq_left hb]
    refine card_le_one.mpr fun d hd e he => ?_
    obtain ⟨hd,hdb⟩ := mem_inter.mp hd
    obtain ⟨he,heb⟩ := mem_inter.mp he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact congrArg r (hk (C.tag_same_block h.feasible hb hdb heb (hr i) (hr j)))
  have hout (x) (hx : x ∈ R) : x ∉ occupied (F \ C.B) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact C.tag_out h.feasible (hr i)
  obtain ⟨H,ho,hsub,hfree,_⟩ := C.incident_requests h (X := ∅) (by
    intro b hb
    rw [union_empty]
    have hle := hcount b hb
    exact ⟨hle,hle.trans (by decide),fun x hx y hy hne =>
      False.elim (hne (card_le_one.mp hle _ hx _ hy))⟩) hout (by simp)
  have hsO := C.single_ordinary hs
  refine ho.no_basic_transversal (hsub hsO) ⟨r,hri,?_⟩
  intro i
  exact C.lift_loose ho.feasible hsO hsub i.property (hf i)
    (hfree _ (mem_image_of_mem _ (mem_univ i))) (ht i)

/-- Every ordinary edge outside the bases is blue. -/
theorem nonbase_blue (hf : f ∈ occupied (F \ C.B) \ bases (F \ C.B)) : f ∈ C.blue := by
  obtain ⟨ho,hn⟩ := mem_sdiff.mp hf
  refine mem_sdiff.mpr ⟨ho,fun hc => hn ?_⟩
  obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hc
  exact mem_biUnion.mpr ⟨_,(mem_sdiff.mp hi).1,hfi⟩

theorem single_edge_blue (h : IsFeasible (triangles G) F) (hs : {S} ∈ F) (he : e ∈ S) :
    e ∈ C.blue := by
  refine C.nonbase_blue (mem_sdiff.mpr ⟨IsFeasible.single_sub (C.single_ordinary hs) he,?_⟩)
  intro hm
  obtain ⟨i,hi,hei⟩ := mem_biUnion.mp hm
  obtain ⟨hi,hic⟩ := mem_filter.mp hi
  have heq := h.owner (mem_sdiff.mp hi).1 hs (fixed_subset _ hei) (by simpa using he)
  simp [heq] at hic

/-- A full contact selection cannot have at most one partner edge on a
released base. The index g is the only permitted exception. -/
theorem no_one_selection (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    {k : S → Sym2 V} (hk : Function.Injective k)
    (hc : ∀ i, ∃ f r, f ∈ C.blue ∧ C.Red r ∧ C.Tag r (k i) ∧
      {i.val,f,r} ∈ triangles G ∧ (f ∈ bases (F \ C.B) → i.val = g)) :
    False := by
  choose f r hf hr htag ht hbase using hc
  let p (i : S) := ({i.val,f i,r i} : Finset (Sym2 V))
  have hp : C.Transversal S p k := by
    refine ⟨hk,fun i => ?_⟩
    have he := C.single_edge_blue h.feasible hs i.property
    have hn : C.Nonface (p i) := by
      intro b hb hsub
      exact disjoint_left.mp (C.rest_disjoint h.feasible (C.single_ordinary hs) hb)
        (by simp : i.val ∈ support {S}) (hsub (mem_insert_self _ _))
    have hd : Disjoint (p i) C.compulsory := by
      refine disjoint_insert_left.mpr ⟨(mem_sdiff.mp he).2,
        disjoint_insert_left.mpr ⟨(mem_sdiff.mp (hf i)).2,disjoint_singleton_left.mpr ?_⟩⟩
      intro hm
      obtain ⟨j,hj,hrj⟩ := mem_biUnion.mp hm
      exact C.red_out h.feasible (hr i) (support_subset_occupied
        (mem_filter.mp (mem_sdiff.mp hj).1).1 (fixed_subset _ hrj))
    exact ⟨ht i,(C.external_triangle h (ht i) hn hd).2 _ (by simp) (hr i),i.property,he,
      f i,hf i,r i,hr i,htag i,rfl⟩
  obtain ⟨i,j,hne,⟨u,hu,hi⟩,v,hv,hj⟩ :=
    C.two_bases h hs hp hf hr (fun _ => rfl)
  have hi' := hbase i (mem_biUnion.mpr ⟨u,C.ordinary hu,hi⟩)
  have hj' := hbase j (mem_biUnion.mpr ⟨v,C.ordinary hv,hj⟩)
  exact hne (Subtype.ext (hi'.trans hj'.symm))

omit [Fintype V] in
private theorem assign_three (hS : S.card = 3) (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ k : S → Sym2 V, Function.Injective k ∧
      ∀ i : S, (i.val = e ∧ k i = a) ∨ (i.val = f ∧ k i = b) ∨ (i.val = g ∧ k i = c) := by
  have hs : ({e,f,g} : Finset _) = S := eq_of_subset_of_card_le
    (insert_subset he (insert_subset hf (singleton_subset_iff.mpr hg)))
    (by simp [card_insert_of_notMem,hef,heg,hfg,hS])
  let k (i : S) := if i.val = e then a else if i.val = f then b else c
  have hc (i : S) : (i.val = e ∧ k i = a) ∨ (i.val = f ∧ k i = b) ∨
      (i.val = g ∧ k i = c) := by
    have hi : i.val ∈ ({e,f,g} : Finset _) := hs.symm ▸ i.property
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with hi|hi|hi <;> simp [k,hi,hef.symm,heg.symm,hfg.symm]
  refine ⟨k,?_,hc⟩
  intro i j heq
  apply Subtype.ext
  have hi := hc i
  have hj := hc j
  grind only

/-- The obstruction with arbitrary reserves on all three edges. -/
theorem no_loose_triple (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (ha : C.LooseKey e a) (hb : C.LooseKey f b) (hc : C.LooseKey g c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have hS := triangles_triple G S ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  obtain ⟨k,hk,hcases⟩ := assign_three hS he hf hg hef heg hfg hab hac hbc
  refine C.no_loose_selection h hs hk fun i => ?_
  rcases hcases i with ⟨hi,hi'⟩|⟨hi,hi'⟩|⟨hi,hi'⟩
  · rw [hi,hi']; exact ha
  · rw [hi,hi']; exact hb
  · rw [hi,hi']; exact hc

/-- Two plain lists and one unrestricted list cannot supply three
distinct classes on the three edges of the same single. -/
theorem no_list_triple (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (ha : C.PlainKey e a) (hb : C.PlainKey f b) (hc : C.AnyKey g c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  rcases hc with hc|hc
  · exact C.no_loose_triple h hs he hf hg hef heg hfg ha.loose hb.loose hc hab hac hbc
  have hS := triangles_triple G S ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  obtain ⟨k,hk,hcases⟩ := assign_three hS he hf hg hef heg hfg hab hac hbc
  refine C.no_one_selection (g := g) h hs hk fun i => ?_
  rcases hcases i with ⟨hi,hi'⟩|⟨hi,hi'⟩|⟨hi,hi'⟩
  · rw [hi,hi']
    obtain ⟨x,hx,z,hz,hr,ht⟩ := ha
    exact ⟨x,z,C.nonbase_blue hx,hr,hz,ht,fun hm => ((mem_sdiff.mp hx).2 hm).elim⟩
  · rw [hi,hi']
    obtain ⟨x,hx,z,hz,hr,ht⟩ := hb
    exact ⟨x,z,C.nonbase_blue hx,hr,hz,ht,fun hm => ((mem_sdiff.mp hx).2 hm).elim⟩
  · rw [hi,hi']
    obtain ⟨x,d,z,hx,hz,hr,ht⟩ := hc
    exact ⟨x,z,hx.blue h.feasible,hr,hz,ht,fun _ => rfl⟩

end Tuza.ColorPlan
