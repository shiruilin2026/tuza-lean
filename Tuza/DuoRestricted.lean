import Tuza.DuoClassify

/-! # A single light ticket in the shared-red D′ case of §21 -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace ShortDuo
variable (D : C.ShortDuo S e f g r s) (H : C.BaseKey g r) (K : C.BlockKit)
include h D H

theorem prime_tail (he : C.fullTriangles e = C.basicTriangles e)
    (hg : (C.fullTriangles g).card ≤ 1) : K.TailCost S S (77/2) := by
  have hf := K.one_demand (S := S) (h.feasible.occupied_edges
    (IsFeasible.single_sub D.single D.right))
  apply ((D.red_pair h K H).union hf).all _ (by norm_num)
  intro T a k I
  have ha := I.2.2.1
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · obtain ⟨_, _, rfl⟩ := D.first.only (he ▸ I.full)
    exact .inl ⟨.inl rfl, (C.tag_exterior D.first.basic.1 (I.key_of_red h.feasible
      (by simp) (.inl D.first.basic.1))).symm⟩
  · exact .inr rfl
  obtain ⟨q,d,Q,ht⟩ := (show C.ExteriorOption a r from ⟨D.first.basic.1,H⟩).triangle
  have hu : {a,q,r} ∈ C.fullTriangles a :=
    C.mem_fullTriangles.mpr ⟨ht,_,Q.blue h.feasible,_,.inl D.first.basic.1,rfl⟩
  obtain rfl := card_le_one.mp hg _ I.full _ hu
  exact .inl ⟨.inr rfl,(C.tag_exterior D.first.basic.1 (I.key_of_red h.feasible
    (by simp) (.inl D.first.basic.1))).symm⟩

include hi

/-- A pair of further exterior options would have to include the shared
red. Its presence on all three sides is impossible. -/
theorem prime_limit : (C.exteriorBases f).card ≤ 1 := by
  rw [←card_exteriorOptions D.single D.right]
  by_contra! hh
  have hu := (other_options h hi D.single D.third D.right D.fg.symm hh).1
  exact D.misses h H (.inr (mem_exteriorOptions.mp (hu (C.mem_baseKeys.mpr H))).2)

theorem prime_plan (he : C.fullTriangles e = C.basicTriangles e)
    (hg : (C.fullTriangles g).card ≤ 1) (W : C.CommonContact S T e p r) :
    C.DuoDuty S {e,p,r} .relaxed ∧
      K.DuoPlan S (halfRequest {e,p,r}) Offer.relaxed.price := by
  have P : C.Primary e p r :=
    ⟨W.triad,C.single_nonbase h.feasible W.second W.right,D.first.basic.1⟩
  have hp : SinglePartner F S {e,p,r} :=
    ⟨_,W.second,W.ne.symm,not_disjoint_iff.mpr ⟨_,by simp,W.right⟩⟩
  obtain ⟨Z,hl,hz,hc⟩ := D.swap.duo_head h.feasible
  have hcost : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 27 := by
    have hh := duo_rate (Nat.add_le_add_left (D.prime_limit h hi H) 1)
    have hb : 72 * rate (1+1) = 27 := by decide +kernel
    exact hz.trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans hb.le)
  refine ⟨⟨⟨e,D.left,P.basic,.inl (by decide +kernel)⟩,hp⟩,
    BlockKit.DuoPlan.lights h.feasible D.single (D.prime_tail h H K he hg).home_at
      (D.gap_lights h hg) Z hl hcost ?_ (by decide +kernel)⟩
  intro σ c R a k I _ hn hh
  have ha := I.2.2.1
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact .inr ⟨rfl,P.singleton D.count_first (he ▸ I.full)⟩
  · exact False.elim (hc K σ c R k I hn hh)
  exact .inl (D.duo_gap h.feasible I hn)

end ShortDuo

include h hi in
theorem DuoPrime.light (K : C.BlockKit) (A : C.DuoPrime S) :
    ∃ T, C.DuoDuty S T .relaxed ∧ K.DuoPlan S (halfRequest T) Offer.relaxed.price := by
  obtain ⟨_,_,_,_,_,D,H,he,hg,T,p,W,_⟩ := A
  exact ⟨_,D.prime_plan h hi H K he hg W⟩

end
end Tuza.ColorPlan
