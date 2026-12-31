import Tuza.MarkPageBill
import Tuza.LocalPageSelection

/-! # Light and conditional receipts for two singleton demands -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}

namespace TicketSite

def DuoRoles (P : C.TicketSite S) : Prop :=
  ∀ j, ((P.request j).role = .light ∨ (P.request j).role = .heads) ∧ (P.request j).paired = false

theorem DuoRoles.safe (H : P.DuoRoles) :
    ∀ j, (P.request j).role ≠ .both ∧ (P.request j).paired = false := by
  intro j
  exact ⟨by rcases (H j).1 with h|h <;> simp [h], (H j).2⟩

private theorem unpaired (H : C.LightContact T) (hv : IsFeasible (triangles G) F) :
    ∃ N : C.Nomination, N.contact = T ∧ N.role = .light ∧ N.paired = false := by
  choose b x hn hf using C.release_ends hv
  obtain ⟨i, a, ⟨hu, hf⟩, rfl⟩ := H.name b x hn hf hv
  unfold UseOn at hu
  unfold demandAt at hf
  split_ifs at hu hf
  · exact ⟨Nomination.light hu hf, tri_swap _ _ _, rfl, rfl⟩
  exact ⟨Nomination.light hu hf, rfl, rfl, rfl⟩

theorem light_receipt (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (hl : ∀ T ∈ U, C.LightEligible S T) :
    ∃ P : C.TicketSite S, P.contacts = U ∧ P.DuoRoles ∧ P.fee = U.card * (27/4) ∧
      ∀ (K : C.BlockKit) σ c T, T ∈ U → ¬K.secured true σ c T → P.Due T true c := by
  choose N hn hr hp using fun T : U =>
    unpaired (show C.LightContact T.val from ⟨S, hs, hl _ T.property⟩) hf
  have hh (i : U) : (N i).demand ∈ S := by
    obtain ⟨e, he, ht, _⟩ := hl i i.property
    obtain ⟨_, _, _, _, _, _, heq⟩ := C.mem_baseTriangles.mp (mem_exteriorBases.mp ht).1
    rwa [← (N i).own_demand hf hs he (by rw [hn, heq]; simp)]
  let P : C.TicketSite S := ⟨hs, U, N, hn, hh,
    fun i _ h => False.elim (by rw [hr] at h; contradiction)⟩
  refine ⟨P, rfl, fun j => ⟨.inl (hr j), hp j⟩, ?_, ?_⟩
  · simp [fee, P, hr, TicketRole.rate]
  intro K σ c T ht hu
  let i : U := ⟨T, ht⟩
  have ha := (N i).activated hf (by rw [hn]; exact hu : ¬ K.secured true σ c (N i).contact)
  refine ⟨i, (hn i).symm, ha, ?_⟩
  simp [P, hr]

theorem conditional_receipt (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (E : (V → Bool) → Prop)
    (hl : ∀ T ∈ U, ∃ N : C.Nomination, N.contact = T ∧ N.demand ∈ S ∧ N.role = .heads ∧ N.paired = false ∧
      ∀ c, N.active c → ¬ E c → spin N.b N.y N.flag c) :
    ∃ P : C.TicketSite S, P.contacts = U ∧ P.DuoRoles ∧ P.fee = U.card * 5 ∧
      ∀ (K : C.BlockKit) σ c T, T ∈ U → ¬K.secured true σ c T → ¬ E c → P.Due T true c := by
  choose N hn hd hr hp hu using fun T : U => hl T T.property
  let P : C.TicketSite S := ⟨hs, U, N, hn, hd,
    fun i _ h => False.elim (by rw [hr] at h; contradiction)⟩
  refine ⟨P, rfl, fun j => ⟨.inr (hr j), hp j⟩, ?_, ?_⟩
  · simp [fee, P, hr, TicketRole.rate]
  intro K σ c T ht hw he
  let i : U := ⟨T, ht⟩
  have ha := (N i).activated hf (by rw [hn]; exact hw : ¬ K.secured true σ c (N i).contact)
  refine ⟨i, (hn i).symm, ha, ?_⟩
  simp [P, hr, hu i c ha he]

end TicketSite

theorem OnlySingles.free (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (H : C.OnlySingles S e) : ¬ C.HasBasicSpoke e := by
  rintro ⟨T, J⟩
  obtain ⟨R, hr, hne, hd⟩ := H T J.basic
  obtain ⟨ht, p, r, ⟨i, hi, hp, _⟩, hred, rfl⟩ := J
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hd
  rw [mem_insert, mem_insert, mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact hne (singleton_injective (hf.owner hr hs (by simpa using hx') (by simpa using he)))
  · have hi' := hf.owner (mem_sdiff.mp (mem_filter.mp hi).1).1 hr hp (by simpa using hx')
    have hc := (mem_filter.mp hi).2
    simp [hi'] at hc
  exact hred (mem_union_left _ (IsFeasible.single_sub hr hx'))

end
end Tuza.ColorPlan
