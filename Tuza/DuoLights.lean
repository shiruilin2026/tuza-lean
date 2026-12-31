import Tuza.DuoOutcome

/-! # Light tickets when one or both old contacts are delegated -/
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
variable (D : C.ShortDuo S e f g r s)
include D h

theorem duo_both {z n : ℚ} (H : K.HomeCost S z) (L : C.Lights S U n)
    (A : C.OnlySingles S e) (B : C.OnlySingles S f)
    (ho : ∀ p ∈ S, C.exteriorBases p ⊆ U)
    (o : Offer) (hw : 9 ≤ o.price ∨ o = .doubled ∧ C.DuoDouble S)
    (hp : z + n * (27 / 4) + 2 * o.price ≤ 86) : K.DuoOutcome S := by
  obtain ⟨p, P⟩ := D.first.basic.primary
  obtain ⟨q, Q⟩ := D.second.basic.primary
  refine .two (o := o) (T := {e, p, r}) (R := {f, q, s})
    ⟨⟨e, D.left, P.basic, hw.imp_right Or.inr⟩, A _ P.basic⟩
    ⟨⟨f, D.right, Q.basic, hw.imp_right Or.inr⟩, B _ Q.basic⟩ ?_
  refine BlockKit.DuoPlan.lights (z := 0) h.feasible D.single H L (fun _ => ∅)
    (.const _) (by simp) ?_ (by simpa)
  intro σ c T t k I _ hn _
  have ht := I.2.2.1
  have hu := ho t ht
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact (D.duo_old h.feasible I hn P).elim (fun he => .inr (.inl ⟨rfl, he⟩))
      (fun hh => .inl (hu hh))
  · exact (D.swap.duo_old h.feasible I hn Q).elim (fun he => .inr (.inr ⟨rfl, he⟩))
      (fun hh => .inl (hu hh))
  exact .inl (hu (D.duo_gap h.feasible I hn))

theorem duo_one {z n a : ℚ} (H : K.HomeCost S z) (L : C.Lights S U n)
    (B : C.OnlySingles S f) (hg : C.exteriorBases g ⊆ U)
    (hf : ∀ σ c T k, C.Incidence S T f k → ¬K.secured true σ c T →
      T ∈ C.basicTriangles f)
    (Z : (V → Bool) → Edges V) (hl : Cut.Reads 21 Z)
    (hz : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ a)
    (hc : ∀ σ c T k, C.Incidence S T e k → ¬K.secured true σ c T → ¬Disjoint T (Z c))
    (o : Offer) (hw : 9 ≤ o.price ∨ o = .large ∧ C.DuoLarge S f)
    (hp : a + z + n * (27 / 4) + o.price ≤ 86) : K.DuoOutcome S := by
  obtain ⟨q, Q⟩ := D.second.basic.primary
  refine .one (o := o) (T := {f, q, s})
    ⟨⟨f, D.right, Q.basic, hw.imp_right Or.inl⟩, B _ Q.basic⟩ ?_
  refine BlockKit.DuoPlan.lights h.feasible D.single H L Z hl hz ?_ hp
  intro σ c T t k I _ hn hh
  have ht := I.2.2.1
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact False.elim (hc σ c T k I hn hh)
  · exact .inr ⟨rfl, Q.singleton D.swap.count_first (hf σ c T k I hn)⟩
  exact .inl (hg (D.duo_gap h.feasible I hn))

theorem duo_one_bare (H : K.HomeCost S 44) (hg : C.fullTriangles g = ∅)
    (B : C.OnlySingles S f) (hf : (C.exteriorBases f).card = 0)
    (o : Offer) (hw : 9 ≤ o.price ∨ o = .large ∧ C.DuoLarge S f)
    (hp : 72 * rate (1 + (C.exteriorBases e).card) + 44 + o.price ≤ 86) :
    K.DuoOutcome S := by
  obtain ⟨Z, hl, hz, hc⟩ := D.duo_head h.feasible
  refine D.duo_one h H (C.no_lights S) B ?_ ?_ Z hl hz (hc K) o hw (by simpa)
  · intro T ht
    exact hg ▸ base_sub_full h.feasible C g (mem_exteriorBases.mp ht).1
  intro σ c T k I hn
  exact I.basic ((I.at_outer h.feasible hn).1.resolve_right fun ho =>
    notMem_empty T (card_eq_zero.mp hf ▸ I.option ho))

theorem duo_light_bare (H : K.HomeCost S 44) (hg : C.fullTriangles g = ∅)
    (A : C.OnlySingles S e) (B : C.OnlySingles S f)
    (o : Offer) (hw : 9 ≤ o.price ∨ o = .doubled ∧ C.DuoDouble S)
    (hp : 44 + ((C.exteriorBases e).card + ((C.exteriorBases f).card : ℚ)) * (27 / 4) +
      2 * o.price ≤ 86) : K.DuoOutcome S := by
  have L := (all_lights D.single D.left (A.free h.feasible D.single D.left)).union
    (all_lights D.single D.right (B.free h.feasible D.single D.right))
  rw [card_exteriorOptions D.single D.left, card_exteriorOptions D.single D.right] at L
  refine D.duo_both h H L A B ?_ o hw hp
  intro p hp
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact subset_union_left
  · exact subset_union_right
  intro T ht
  exact False.elim (notMem_empty T (hg ▸ base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1))

end ShortDuo
end
end Tuza.ColorPlan
