import Tuza.BaseOptions

/-! # Exposing red edges while reserving the input of one base contact -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}

theorem SparseRequests.plus_input (hs : C.SparseRequests R)
    (hcompat : ∀ r ∈ R, C.InputOK d r) (i) (hi : i ∈ C.B) :
    (R ∩ C.zone i).card ≤ 1 ∧ ((R ∪ {d}) ∩ C.zone i).card ≤ 2 ∧
      ∀ q ∈ (R ∪ {d}) ∩ C.zone i, ∀ q' ∈ (R ∪ {d}) ∩ C.zone i, q ≠ q' → ¬Apart q q' := by
  refine ⟨hs i hi,?_,?_⟩
  · rw [union_inter_distrib_right]
    have hv : (({d} : Finset _) ∩ C.zone i).card ≤ 1 :=
      (card_le_card inter_subset_left).trans (card_singleton _).le
    exact (card_union_le _ _).trans (Nat.add_le_add (hs i hi) hv)
  · intro q hq t ht hn
    obtain ⟨hq,hqi⟩ := mem_inter.mp hq
    obtain ⟨ht,hti⟩ := mem_inter.mp ht
    rw [mem_union,mem_singleton] at hq ht
    rcases hq with hqr|rfl <;> rcases ht with htr|rfl
    · exact False.elim (hn (card_le_one.mp (hs i hi) _ (mem_inter.mpr ⟨hqr,hqi⟩)
        _ (mem_inter.mpr ⟨htr,hti⟩)))
    · exact fun ha => hcompat q hqr i hi hti hqi ha.symm
    · exact hcompat _ htr i hi hqi hti
    · exact False.elim (hn rfl)

include h in
theorem BaseOption.expose {S : Finset (Sym2 V)} (w : C.BaseOption a x u d r)
    (hs : {S} ∈ F) (he : s(a,x) ∈ S) (hr : r ∈ R) (hsp : C.SparseRequests R)
    (hred : ∀ s ∈ R, C.Red s) (hcompat : ∀ s ∈ R, C.InputOK d s) :
    ∃ H U, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      (∀ s ∈ R, s ∉ occupied H) ∧ BaseOpening G H U (tri a x u) s(a,x) d := by
  obtain ⟨f,hcall,heq⟩ := w.data
  obtain ⟨H,ho,hsub,hout,hcore,_⟩ := C.incident_requests h
    (hsp.plus_input hcompat) (fun s hsr => C.red_out h.feasible (hred s hsr))
    (by simp [C.calls_free h.feasible hcall])
  obtain ⟨U,hU,hf,hd⟩ := hcall
  obtain ⟨hU,hc⟩ := mem_filter.mp (C.ordinary hU)
  have hbook : U ∈ books F := mem_filter.mpr ⟨(mem_sdiff.mp hU).1,hc⟩
  refine ⟨H,U,ho,hsub,hout,mem_filter.mpr ⟨hsub hU,hc⟩,w.triangle,hd,hcore _ (by simp),?_,?_⟩
  · intro hm
    obtain ⟨v,hv,hv'⟩ := common_vertex_in_triangle w.triangle (by simp [heq] : s(a,x) ∈ _) hm
    exact h.feasible.input_off_single hs hbook hf hd he w.triangle (by simp [heq])
      (by simp [heq]) hv' ⟨_,by simpa using he,hv⟩
  · intro e hm he
    rw [heq,mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr hf
    · exact False.elim (hout _ hr he)

theorem OpenTip.repeated {D : GroupFamily (Sym2 V)}
    (w : C.OpenTip a x u r) (L : DeletedSingles D H) (hsub : F \ C.B ⊆ H)
    (he : s(a,x) ∈ occupied D) (hd : d ∉ core H) (hne : d ≠ r)
    (hm : d ∈ tri a x u) : d ∈ occupied (H \ D) := by
  obtain ⟨f,hf,heq⟩ := w.edge
  rw [heq,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|hh
  · exact False.elim (hd (L.core_mem he))
  · exact L.remaining hd (occupied_mono hsub (mem_sdiff.mp hf).1)
  · exact False.elim (hne hh)

end Tuza.ColorPlan
