import Tuza.Draft21Reduce

/-! ## §21. Retaining the offer through the short-list constructions

The presence of a dispensable partner can force a more expensive tariff.
For that branch keep the actual nonstandard offer through the one- and
two-request purchases. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}


open scoped Classical

def BlockKit.Nonstandard21 (K : C.BlockKit) (S : Edges V) : Prop :=
  ∃ A : DraftRow K S, A.offer ≠ .standard

theorem BlockKit.Nonstandard21.one (A : C.DraftDuty S T o)
    (H : K.DraftPlan S (halfRequest T) o.price)
    (hn : o ≠ .standard) : K.Nonstandard21 S := by
  obtain ⟨R,Y,hR,hl,hp,hc⟩ := H
  refine ⟨⟨o,{T},by simp,by simpa using A,R,hR,Y,hl,by simpa using hp,?_⟩,hn⟩
  simpa only [halfRequest,mem_singleton] using hc

theorem BlockKit.Nonstandard21.two (A : C.DraftDuty S T o) (B : C.DraftDuty S R o)
    (H : K.DraftPlan S (bothRequests T R) (2 * o.price))
    (hn : o ≠ .standard) : K.Nonstandard21 S := by
  obtain ⟨P,Y,hP,hl,hp,hc⟩ := H
  refine ⟨⟨o,{T,R},card_le_two.trans (by decide),?_,P,hP,Y,hl,?_,?_⟩,hn⟩
  · intro W hw
    rcases mem_insert.mp hw with rfl|hh
    · exact A
    exact (mem_singleton.mp hh).symm ▸ B
  · refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ ?_)) hp
    · exact_mod_cast (card_le_two : ({T,R} : Finset _).card ≤ 2)
    · unfold Offer.price
      positivity
  intro b σ c W e k I hd hn hs
  refine (hc b σ c W e k I hd hn hs).imp_right ?_
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s)
include D h

theorem alternative_both {z n : ℚ} (H : K.DraftHome S z) (L : C.Lights S U n)
    (A : C.OnlySingles S e) (B : C.OnlySingles S f)
    (ho : ∀ p ∈ S, C.exteriorBases p ⊆ U)
    (o : Offer) (ha : C.DraftSide S e r o) (hb : C.DraftSide S f s o)
    (hw : 9 ≤ o.price ∨ o = .doubled ∧ C.DuoDouble S)
    (hp : z + n * (27 / 4) + 2 * o.price ≤ 86) (hne : o ≠ .standard) :
    K.Nonstandard21 S := by
  obtain ⟨p, P⟩ := D.first.basic.primary
  obtain ⟨q, Q⟩ := D.second.basic.primary
  refine .two (o := o) (T := {e, p, r}) (R := {f, q, s})
    ⟨⟨⟨e, D.left, P.basic, hw.imp_right Or.inr⟩, A _ P.basic⟩, e,D.left,p,r,P,rfl,ha⟩
    ⟨⟨⟨f, D.right, Q.basic, hw.imp_right Or.inr⟩, B _ Q.basic⟩,f,D.right,q,s,Q,rfl,hb⟩ ?_ hne
  refine BlockKit.DraftPlan.lights (z := 0) h.feasible D.single H L (fun _ => ∅)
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

theorem alternative_one {z n a : ℚ} (H : K.DraftHome S z) (L : C.Lights S U n)
    (B : C.OnlySingles S f) (hg : C.exteriorBases g ⊆ U)
    (hf : ∀ σ c T k, C.Incidence S T f k → ¬K.secured true σ c T →
      T ∈ C.basicTriangles f)
    (Z : (V → Bool) → Edges V) (hl : Cut.Reads 21 Z)
    (hz : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ a)
    (hc : ∀ σ c T k, C.Incidence S T e k → ¬K.secured true σ c T → ¬Disjoint T (Z c))
    (o : Offer) (hb : C.DraftSide S f s o)
    (hw : 9 ≤ o.price ∨ o = .large ∧ C.DuoLarge S f)
    (hp : a + z + n * (27 / 4) + o.price ≤ 86) (hne : o ≠ .standard) :
    K.Nonstandard21 S := by
  obtain ⟨q, Q⟩ := D.second.basic.primary
  refine .one (o := o) (T := {f, q, s})
    ⟨⟨⟨f, D.right, Q.basic, hw.imp_right Or.inl⟩, B _ Q.basic⟩,f,D.right,q,s,Q,rfl,hb⟩ ?_ hne
  refine BlockKit.DraftPlan.lights h.feasible D.single H L Z hl hz ?_ hp
  intro σ c T t k I _ hn hh
  have ht := I.2.2.1
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact False.elim (hc σ c T k I hn hh)
  · exact .inr ⟨rfl, Q.singleton D.swap.count_first (hf σ c T k I hn)⟩
  exact .inl (hg (D.duo_gap h.feasible I hn))

theorem alternative_one_bare (H : K.DraftHome S 44) (hg : C.fullTriangles g = ∅)
    (B : C.OnlySingles S f) (hf : (C.exteriorBases f).card = 0)
    (o : Offer) (hb : C.DraftSide S f s o)
    (hw : 9 ≤ o.price ∨ o = .large ∧ C.DuoLarge S f)
    (hp : 72 * rate (1 + (C.exteriorBases e).card) + 44 + o.price ≤ 86) (hne : o ≠ .standard) :
    K.Nonstandard21 S := by
  obtain ⟨Z, hl, hz, hc⟩ := D.duo_head h.feasible
  refine D.alternative_one h H (C.no_lights S) B ?_ ?_ Z hl hz (hc K) o hb hw (by simpa) hne
  · intro T ht
    exact hg ▸ base_sub_full h.feasible C g (mem_exteriorBases.mp ht).1
  intro σ c T k I hn
  exact I.basic ((I.at_outer h.feasible hn).1.resolve_right fun ho =>
    notMem_empty T (card_eq_zero.mp hf ▸ I.option ho))

theorem alternative_light_bare (H : K.DraftHome S 44) (hg : C.fullTriangles g = ∅)
    (A : C.OnlySingles S e) (B : C.OnlySingles S f)
    (o : Offer) (ha : C.DraftSide S e r o) (hb : C.DraftSide S f s o)
    (hw : 9 ≤ o.price ∨ o = .doubled ∧ C.DuoDouble S)
    (hp : 44 + ((C.exteriorBases e).card + ((C.exteriorBases f).card : ℚ)) * (27 / 4) +
      2 * o.price ≤ 86) (hne : o ≠ .standard) :
    K.Nonstandard21 S := by
  have L := (all_lights D.single D.left (A.free h.feasible D.single D.left)).union
    (all_lights D.single D.right (B.free h.feasible D.single D.right))
  rw [card_exteriorOptions D.single D.left, card_exteriorOptions D.single D.right] at L
  refine D.alternative_both h H L A B ?_ o ha hb hw hp hne
  intro p hp
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact subset_union_left
  · exact subset_union_right
  intro T ht
  exact False.elim (notMem_empty T (hg ▸ base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1))

variable (K : C.BlockKit)

theorem alternative_changed {z : ℚ} {n m : ℕ} (H : C.BaseKey g r)
    (ht : K.DraftHome S z) (hg : (C.fullTriangles g).card ≤ n)
    (he : (C.fullTriangles e).card ≤ m) (hf : C.exteriorBases f = ∅)
    (hp : 72 * rate m + z + n * (27 / 4) + Offer.dispensableX.price ≤ 86) :
    K.Nonstandard21 S := by
  obtain ⟨Z,hl,hz,hc⟩ := duo_purchase h.feasible D.single D.left (Subset.refl (C.fullTriangles e))
  have hh : C.OnlySingles S f :=
    fun _ hT => D.partner_second h ⟨D.first.basic.1,H⟩ (D.no_same h H) hT
  refine D.alternative_one h ht (D.gap_lights h hg) hh (Subset.refl _) ?_ Z hl
    (hz.trans (mul_le_mul_of_nonneg_left (duo_rate he) (by norm_num)))
    (fun σ c T k I hn => hc K σ c T I.full hn)
    .dispensableX (DraftSide.option D.third D.fg.symm ⟨D.first.basic.1,H⟩ (D.no_same h H))
    (.inl (by decide +kernel)) hp (by decide)
  intro σ c T k I hn
  exact I.basic ((I.at_outer h.feasible hn).1.resolve_right fun ha =>
    notMem_empty _ (hf ▸ I.option ha))

end ShortDuo

namespace ShortDuo
variable (D : C.ShortDuo S e f g r r) (K : C.BlockKit)
include D h hi

theorem alternative_shared (H : C.ExteriorOption g k) (A : C.BaseKey e a) :
    K.Nonstandard21 S := by
  obtain ⟨_,hf,hp⟩ := D.shared_total h hi K H A
  have he : C.OnlySingles S e := fun _ ht => D.basic_common h H ht
  have hF : C.OnlySingles S f := fun _ ht => D.swap.basic_common h H ht
  have hh := (all_lights D.single D.left (he.free h.feasible D.single D.left)).union
    (all_lights D.single D.third D.gap_free)
  have ho : ∀ p ∈ S, C.exteriorBases p ⊆ C.exteriorBases e ∪ C.exteriorBases g := by
    intro p hm
    rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact subset_union_left
    · rw [no_exterior_full h D.single D.right hf]
      exact empty_subset _
    exact subset_union_right
  let n := (C.exteriorOptions e).card + (C.exteriorOptions g).card
  let o : Offer := if n = 4 then .doubled else .dispensableX
  refine D.alternative_both h hp.draft_home hh he hF ho o
    (DraftSide.option D.third D.eg.symm H (D.old_ne h H.2))
    (DraftSide.option D.third D.fg.symm H (D.old_ne h H.2)) ?_ ?_ (by unfold o; split <;> decide)
  · unfold o
    split
    · rename_i h4
      have ho' := D.four_options h hi H A (le_of_eq h4.symm)
      have hS := (h.feasible.valid _ D.single).subset (mem_singleton_self _)
      have heq : S = {e,g,f} := (D.different_face h).trans (by rw [pair_comm])
      obtain ⟨α,x,y,rfl,rfl,rfl,rfl⟩ := named_contact hS heq
      obtain ⟨u,v,M⟩ := DoubleOption.of_two h.feasible D.single ho'
      exact .inr ⟨rfl,α,x,y,u,v,rfl,M⟩
    exact .inl (by decide +kernel)
  unfold pairedDebit o n
  rw [Nat.cast_add]
  split <;> linarith

end ShortDuo

end
end Tuza.ColorPlan
