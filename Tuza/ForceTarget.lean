import Tuza.ChoiceTrade
import Tuza.RedRequests
import Tuza.SharedRequests
import Tuza.CommonTarget
import Tuza.SamePage

/-! # The cost of a pair of demands (Lemma 3.2)

A conflict-free pair forces an ordinary target with the two inputs
on different pages. Sharing a red block at the common vertex is
impossible when the two inputs are on one page.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {s₀ i : S} {t₀ j : T}
    {p : S → Finset (Sym2 V)} {q : T → Finset (Sym2 V)}
    {κ f r d : S → Sym2 V} {ℓ g a e : T → Sym2 V}
    (A : C.Branch S s₀ p κ f r d) (Y : C.Branch T t₀ q ℓ g a e)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hw : p s₀ = q t₀) (hne : S ≠ T) (hi : i ≠ s₀) (hj : j ≠ t₀)

omit [DecidableEq V] [Fintype V] in
private theorem lift_book {b : PageGroup (Sym2 V)} {O H : GroupFamily (Sym2 V)}
    (hs : O ⊆ H) (hb : b ∈ books O) : b ∈ books H :=
  mem_filter.mpr ⟨hs (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩

include A Y h hinj hw hne hi hj in
theorem Branch.force_target (hk : κ s₀ = ℓ t₀)
    (hdis : Disjoint (p i) (q j)) (had : κ i ≠ ℓ j) :
    ∃ k ∈ books (F \ C.B), d i ∈ support k ∧ e j ∈ support k ∧
      (∀ t ∈ k, d i ∈ t → e j ∉ t) := by
  have hde := A.distinct_inputs Y h hinj hw hne i hi j hj
  obtain ⟨b,c,D,P,L⟩ := A.choice_trade Y h hw hne hi hj hdis hde
  have hreq := red_requests h A Y hk hi hj had (fun b hb hd he =>
    (A.same_target Y h hinj hw hne i hi j hj b hb hd he).1)
  let R : Finset (Sym2 V) := {r s₀,r i,a j}
  let X : Finset (Sym2 V) := {d i,e j}
  have hr : ∀ x ∈ R, x ∉ occupied (F \ C.B) := by
    intro x hx
    apply C.red_out h.feasible
    simp only [R,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact A.red _
    · exact A.red _
    · exact Y.red _
  have hx : ∀ x ∈ X, x ∉ core (F \ C.B) := by
    intro x hx
    simp only [X,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact C.calls_free h.feasible (A.calls _ hi)
    · exact C.calls_free h.feasible (Y.calls _ hj)
  obtain ⟨H,ho,hs,hout,hcore,htrack⟩ := C.incident_requests h hreq hr hx
  have hav : ¬ Avoidable H {d i,e j} := by
    refine ho.blocking_pair (lift_book hs L.left) (lift_book hs L.right) L.diff
      L.close_left L.close_right L.ne (L.sub.trans hs) L.out_left L.out_right
      L.pack L.gain L.miss_left L.miss_right ?_
    intro x hx hxo
    rcases L.uses x hx with hm|hm|hm|hm
    · exact .inl hm
    · exact .inr (.inl hm)
    · exact .inr (.inr hm)
    exact False.elim (hout x (by simpa only [mem_insert,mem_singleton] using hm) hxo)
  have hd : d i ∈ X := by simp [X]
  have he : e j ∈ X := by simp [X]
  obtain ⟨k,hk,hdk,hek,_,hsep⟩ := ho.feasible.blocked_at (hcore _ hd) (hcore _ he) hav
  have ho' : k ∈ F \ C.B := by
    by_contra hn
    exact hde (card_le_one.mp (htrack _ (mem_filter.mp hk).1 hn)
      _ (mem_inter.mpr ⟨hd,hdk⟩) _ (mem_inter.mpr ⟨he,hek⟩))
  exact ⟨k,mem_filter.mpr ⟨ho',(mem_filter.mp hk).2⟩,hdk,hek,hsep⟩

include A Y h hinj hw hne hi hj in
theorem Branch.shared_impossible {k : PageGroup (Sym2 V)} (hk : k ∈ books (F \ C.B))
    (hd : d i ∉ fixedEdges k) (he : e j ∉ fixedEdges k)
    (hpage : ∃ t ∈ k, d i ∈ t ∧ e j ∈ t)
    (hdis : Disjoint (p i) (q j)) (heq : κ i = ℓ j)
    (hcommon : ∃ u, u ∈ r i ∧ u ∈ a j) : False := by
  have hde := A.distinct_inputs Y h hinj hw hne i hi j hj
  obtain ⟨b,c,D,P,L⟩ := A.choice_trade Y h hw hne hi hj hdis hde
  have htag : C.Tag (a j) (κ i) := by rw [heq]; exact Y.tag j
  obtain ⟨H,ho,hs,hw',hr',ha'⟩ := C.shared_requests h (A.red s₀) (A.red i) (Y.red j)
    (A.tag s₀) (A.tag i) htag (A.trans.1.ne hi.symm) hcommon
  have hkeep := same_page_avoid (mem_filter.mp hk).2 hd he hpage
  obtain ⟨t,ht,hdt,het⟩ := hpage
  have hmiss {z} (hz : z ∈ books (F \ C.B)) : a j ∉ support z :=
    fun hm => C.red_out h.feasible (Y.red j)
      (support_subset_occupied (mem_filter.mp hz).1 hm)
  refine ho.shared_trade (lift_book hs L.left) (lift_book hs L.right) L.diff
    L.close_left L.close_right L.ne (L.sub.trans hs) L.out_left L.out_right L.pack
    L.gain L.miss_left L.miss_right ?_ (hs (mem_filter.mp hk).1)
    (mem_biUnion.mpr ⟨t,ht,hdt⟩) (mem_biUnion.mpr ⟨t,ht,het⟩) hkeep ha' (hmiss hk)
    (hmiss L.left) (hmiss L.right)
  intro x hx hxo
  rcases L.uses x hx with hm|hm|hm|rfl|rfl|hm
  · exact .inl hm
  · exact .inr (.inl hm)
  · exact .inr (.inr (.inl hm))
  · exact False.elim (hw' hxo)
  · exact False.elim (hr' hxo)
  · exact .inr (.inr (.inr hm))

end Tuza.ColorPlan
