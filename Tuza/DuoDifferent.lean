import Tuza.DuoShared
import Tuza.DuoMarks

/-! # Light tickets for different old reds when the third demand grows (§21) -/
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


namespace ShortDuo
variable (D : C.ShortDuo S e f g r s) (K : C.BlockKit)

include D h

theorem gap_lights {n : ℕ} (hc : (C.fullTriangles g).card ≤ n) :
    C.Lights S (C.exteriorBases g) n := by
  have hl := all_lights D.single D.third D.gap_free
  refine ⟨hl.1,?_⟩
  apply Nat.cast_le.mpr
  have hs : C.exteriorBases g ⊆ C.fullTriangles g :=
    fun _ ht => base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1
  exact (card_le_card hs).trans hc

theorem pay_changed {z : ℚ} {n m : ℕ} (H : C.BaseKey g r)
    (ht : K.HomeCost S z) (hg : (C.fullTriangles g).card ≤ n)
    (he : (C.fullTriangles e).card ≤ m) (hf : C.exteriorBases f = ∅)
    (hp : 72 * rate m + z + n * (27 / 4) + Offer.dispensableX.price ≤ 86) :
    K.DuoOutcome S := by
  obtain ⟨Z,hl,hz,hc⟩ := duo_purchase h.feasible D.single D.left (Subset.refl (C.fullTriangles e))
  have hh : C.OnlySingles S f :=
    fun _ hT => D.partner_second h ⟨D.first.basic.1,H⟩ (D.no_same h H) hT
  refine D.duo_one h ht (D.gap_lights h hg) hh (Subset.refl _) ?_ Z hl
    (hz.trans (mul_le_mul_of_nonneg_left (duo_rate he) (by norm_num)))
    (fun σ c T k I hn => hc K σ c T I.full hn)
    .dispensableX (.inl (by decide +kernel)) hp
  intro σ c T k I hn
  exact I.basic ((I.at_outer h.feasible hn).1.resolve_right fun ha =>
    notMem_empty _ (hf ▸ I.option ha))

include hi in
theorem different_pays (H : C.BaseKey g r) (hn : ¬C.IndependentList S) : K.DuoOutcome S := by
  rcases D.oriented_cases h hi K H with ⟨J,_⟩ | ⟨k,Q,hf,he,_⟩ | ⟨he,hg,hsp|pr⟩
  · have hd := D.no_same h H
    have he := (D.both_third h hi hd H J).1
    have hf := (D.swap.both_third h hi hd.symm J H).1
    exact D.pay_changed h K H (D.two_ends h hi K H J).home_at
      (D.third_lists h hd).2.2 (m := 1) (by rw [he,D.count_first])
      (no_exterior_full h D.single D.right hf) (by decide +kernel)
  · have hf' : C.exteriorBases f = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun T hT => notMem_empty _ (hf ▸ (mem_exteriorBases.mp hT).1)
    exact D.pay_changed h K H (D.block_tail h hi K H Q)
      (D.unique_third h hi H Q).2 he hf' (by decide +kernel)
  · obtain ⟨T,B⟩ := hsp
    exact False.elim (hn (.spoke D H he B))
  exact .prime ⟨_,_,_,_,_,D,H,he,hg,pr⟩

end ShortDuo
end
end Tuza.ColorPlan
