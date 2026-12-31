import Tuza.Branch
import Tuza.Adjacent

/-! # Structure of all transversals (Lemma 3.1) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)} (C : ColorPlan G F)
  (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
  {p : S → Finset (Sym2 V)} {k f r : S → Sym2 V}
  (hp : C.Transversal S p k) (hf : ∀ i, f i ∈ C.blue)
  (hr : ∀ i, C.Red (r i)) (heq : ∀ i, p i = {i.val,f i,r i})
  {i j : S} {d e : Sym2 V}

include h hs hp hf hr heq in
theorem paired_inputs (hinj : C.DistinctInputs) (hij : i ≠ j)
    (hca : C.Calls (f i) d) (hcb : C.Calls (f j) e) :
    C.Paired d e ∧ Apart (f i) (f j) := by
  obtain ⟨H,ho,hsub,hout,hc,htrack⟩ := C.expose_tracked h hs hp hr heq
  have hd := hc i d hca
  have he := hc j e hcb
  have hav := C.nonavoidable_pair h hs hp hf hr heq ho hsub hout hinj hij hca hcb
  obtain ⟨z,hz,hdz,hez,hall,_⟩ := ho.feasible.blocked_at hd he hav
  obtain ⟨a,ha,hfa,hda⟩ := hca
  obtain ⟨b,hb,hfb,heb⟩ := hcb
  have lift (x) (hx : x ∈ C.release) : x ∈ books H :=
    mem_filter.mpr ⟨hsub (mem_filter.mp (C.ordinary hx)).1,(mem_filter.mp (C.ordinary hx)).2⟩
  have hsep := hp.separated h hs hij
  have hzt := (mem_filter.mp hz).1
  have hgeo := ho.opposite_inputs (hsub (C.single_ordinary hs)) (hp.2 i).1 (hp.2 j).1 hsep
    i.property j.property (heq i) (heq j) (hout i) (hout j) (lift a ha) (lift b hb)
    hfa hfb hda heb hz (fun hx => hd (mem_biUnion.mpr ⟨z,hzt,hx⟩))
    (fun hx => he (mem_biUnion.mpr ⟨z,hzt,hx⟩)) hall
  refine ⟨⟨hgeo.1,?_⟩,hgeo.2⟩
  rcases htrack z hzt with hzo|⟨b,hb,hsub⟩
  · obtain ⟨hzo,hn⟩ := mem_sdiff.mp hzo
    exact ⟨z,mem_filter.mpr ⟨hzo,(mem_filter.mp hz).2⟩,by simpa [zone,hn] using hdz,
      by simpa [zone,hn] using hez⟩
  · exact ⟨b,C.sub hb, by simpa [zone,hb] using hsub hdz, by simpa [zone,hb] using hsub hez⟩

include h hs hp in
theorem branch_at (hinj : C.DistinctInputs) (s₀ : S) (h₀ : SinglePartner F S (p s₀)) :
    ∃ f r d, C.Branch S s₀ p k f r d := by
  let _ : Nonempty (Sym2 V) := ⟨s₀.val⟩
  choose f hf r hr htag heq using fun i => (hp.2 i).2.2.2.2
  have hcall (i : S) (hi : i ≠ s₀) : ∃ a, C.Calls (f i) a := by
    obtain ⟨b,hb,hbase⟩ := C.pair_of_bases h hs hp hf hr heq s₀ h₀ i hi
    obtain ⟨a,ha,_⟩ := C.input b hb
    exact ⟨a,b,hb,hbase,ha⟩
  choose! d hd using hcall
  exact ⟨f,r,d,hs,hp,hf,hr,htag,heq,hd,fun i hi j hj hij =>
    C.paired_inputs h hs hp hf hr heq hinj hij (hd i hi) (hd j hj)⟩

include h in
/-- The remaining indices in a branch are the two base contacts. Their
inputs are paired and their bases have no common endpoint. -/
theorem structured (hinj : C.DistinctInputs) :
    (∀ T ∈ triangles G, C.Contact T → ∃ S, {S} ∈ F ∧ ¬ Disjoint T S) ∧
    ∀ S, {S} ∈ F → ∀ p k, C.Transversal S p k →
      ∃ s₀, SinglePartner F S (p s₀) ∧ ((univ : Finset S).erase s₀).card = 2 ∧
        ∃ f r d, C.Branch S s₀ p k f r d := by
  refine ⟨fun _ ht hc => C.all_contacts_meet h ht hc,?_⟩
  intro S hs p k hp
  obtain ⟨s₀,h₀⟩ := C.transversal_partner h hs hp hinj
  refine ⟨s₀,h₀,?_,C.branch_at h hs hp hinj s₀ h₀⟩
  have hc := triangles_triple G S ((h.feasible.valid _ hs).subset (mem_singleton_self S))
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_coe,hc]

end Tuza.ColorPlan
