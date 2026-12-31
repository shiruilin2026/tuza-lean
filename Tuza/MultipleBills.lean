import Tuza.MultiplePay

/-! # Local graph bills for a short demand with at least three additions (§16) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Tickets
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section

namespace MultipleLengths
variable (A : C.MultipleLengths u v x)

include A in
theorem short_list (ht : T ∈ C.fullTriangles s(u,x)) :
    T ∈ C.basicTriangles s(u,x) ∨ T ∈ C.baseTriangles s(u,x) := by
  obtain ⟨ht,p,hp,r,hr,rfl⟩ := C.mem_fullTriangles.mp ht
  by_cases hb : p ∈ Tuza.bases (F \ C.B)
  · obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hb
    have hi' := C.released_base hi hp hpi
    obtain ⟨d,hd,_⟩ := C.input _ hi'
    exact .inr (C.mem_baseTriangles.mpr ⟨ht,p,d,r,⟨i,hi',hpi,hd⟩,hr,rfl⟩)
  have hn := mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,hb⟩
  rcases hr with hr|hr
  · exact .inl (C.mem_basicTriangles.mpr ⟨ht,_,hn,r,hr,rfl⟩)
  obtain ⟨i,hi,hri⟩ := C.inBlock _ hr
  exact False.elim (A.no_mark ⟨i,hi,p,hn,r,by simpa [zone,hi] using hri,.inr hr,ht⟩)

include A h hinj

theorem no_long_book (hc : 3 ≤ (C.baseTriangles s(u,x)).card) (T) :
    ¬ C.BookContact s(v,x) T := by
  rintro (hb|⟨ht,p,r,hp,hr,rfl⟩)
  · rw [A.no_base h hinj hc] at hb
    exact notMem_empty _ hb
  obtain ⟨hf,he,hne⟩ := A.arms h
  obtain ⟨k,hk⟩ := C.tag_of_red hr
  obtain ⟨l,hl,hkl⟩ := (C.two_base h A.single he A.bases).avoid k
  obtain ⟨_,hs,_,hh⟩ := C.base_loose_single h A.single he hf hne hl hp.nonbase hk ht hkl.symm
  exact hp.off_single hs hh

omit hinj in
/-- Take the long demand on crossing and the short one on any
activation, including every marked full contact. -/
theorem two_tail (hb : (C.baseTriangles s(u,x)).card = 2) :
    ∃ buy : (V → Bool) → Finset (Sym2 V),
      (∀ c, ∀ e, e = s(u,x) ∨ e = s(v,x) → ∀ T ∈ C.fullTriangles e,
        (∃ p ∈ T, p ∈ C.blue ∧ Cut.same c p = true) ∨ ¬ Disjoint T (buy c)) ∧
      44 * (𝔼 c, ((buy c).card : ℚ)) ≤ 165/4 := by
  have hS := (h.feasible.valid _ A.single).subset (mem_singleton_self _)
  have hu := triangle_subset_edges G hS (A.arms h).2.1
  have hv := triangle_subset_edges G hS (A.arms h).1
  let R := C.fullTriangles s(u,x)
  have hr : R.card ≤ 3 := by
    have hh : R ⊆ C.basicTriangles s(u,x) ∪ C.baseTriangles s(u,x) :=
      fun _ ht => mem_union.mpr (A.short_list ht)
    refine (card_le_card hh).trans ((card_union_le _ _).trans ?_)
    rw [hb,A.short]
  have hit (i : R) : ∃ p ∈ i.val, C.Trial s(u,x) p := by
    obtain ⟨ht,p,hp,r,hr,heq⟩ := C.mem_fullTriangles.mp i.property
    rw [heq] at ht ⊢
    exact ⟨p,by simp,hp,r,hr,ht⟩
  choose p hp ht using hit
  let B := R.attach.image p
  have hc : B.card ≤ 3 := card_image_le.trans (by simpa using hr)
  have D : C.Tests s(u,x) B := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact ht i
  let buy := fun c : V → Bool =>
    (if longTake s(u,x) B c then ({s(u,x)} : Finset _) else ∅) ∪
    (if Cut.same c s(v,x) = false then {s(v,x)} else ∅)
  refine ⟨buy,?_,?_⟩
  · intro c e he T hT
    obtain ⟨_,_,_,_,_,heq⟩ := C.mem_fullTriangles.mp hT
    have hem : e ∈ T := by rw [heq]; simp
    by_cases hx : Cut.same c e = false
    case neg =>
      have hed : e ∈ tri u v x := he.elim (fun he => he.symm ▸ (A.arms h).2.1)
        (fun he => he.symm ▸ (A.arms h).1)
      exact .inl ⟨_,hem,C.single_edge_blue h.feasible A.single hed,Bool.eq_true_of_not_eq_false hx⟩
    rcases he with rfl|rfl
    · let i : R := ⟨T,hT⟩
      cases hh : Cut.same c (p i) with
      | true => exact .inl ⟨_,hp i,(ht i).blue,hh⟩
      | false =>
        have hw : longTake s(u,x) B c :=
          ⟨_,mem_image_of_mem _ (mem_attach R i),hx,hh⟩
        exact .inr (not_disjoint_iff.mpr ⟨_,hem,mem_union_left _ (by simp [hw])⟩)
    exact .inr (not_disjoint_iff.mpr ⟨_,hem,mem_union_right _ (by simp [hx])⟩)
  have hbuy : (𝔼 c, ((buy c).card : ℚ)) ≤ mass (longTake s(u,x) B) + 1/2 := by
    rw [Tickets.mass,← Cut.edge_half hv false,← expect_add_distrib]
    apply expect_le_expect
    intro c _
    by_cases hx : longTake s(u,x) B c <;> by_cases hy : Cut.same c s(v,x) = false <;>
      simp only [buy,hx,hy,bit,↓reduceIte] <;> norm_num
    all_goals exact_mod_cast (card_le_two : ({s(u,x),s(v,x)} : Finset _).card ≤ 2)
  have hrate := longTake_bound h.feasible hu D
  have hh : 1/16 ≤ halfPow (B.card + 1) :=
    le_trans (by decide +kernel : (1/16 : ℚ) ≤ halfPow 4) (Credits.halfPow_anti (by omega))
  linarith only [hbuy,hrate,hh]

variable (K : C.BlockKit) (I : C.RegularIndex) (P : I.Plans)

theorem high_bill (hy : 3 ≤ (C.exteriorBases s(u,x)).card)
    (D : C.Tests s(v,x) T) :
    22 + 44 * (𝔼 c, 𝔼 σ, ((K.payFull s(v,x) σ c).card : ℚ)) +
      (if (C.exteriorBases s(u,x)).card = 3 then 3*(27/4)+12 else 36) +
      5*((I.enabledBasic P (tri u v x) s(v,x)).card : ℚ) +
      (72 * mass (longTake s(v,x) T) - 39/4*T.card) ≤ 86 := by
  have he := triangle_subset_edges G ((h.feasible.valid _ A.single).subset
    (mem_singleton_self _)) (A.arms h).1
  have ht := A.tail_bill h hinj K (hy.trans (A.counts h hinj).2)
  have hn := longTake_net h.feasible he D
  obtain ⟨hc,h₀⟩ := A.regular_count h hinj I P hy
  have hcc : ((I.enabledBasic P (tri u v x) s(v,x)).card : ℚ) ≤ 1 := by exact_mod_cast hc
  split
  · linarith
  rw [h₀ (by omega),card_empty,Nat.cast_zero]
  linarith

theorem spoke_bill (hy : 3 ≤ (C.exteriorBases s(u,x)).card)
    (B : C.ShortSpoke (tri u v x) s(v,x) s(u,x) a r i)
    (D : C.Tests s(v,x) T) :
    22 + 44 * (𝔼 c, 𝔼 σ, ((K.payFull s(v,x) σ c).card : ℚ)) + 36 +
      5*((I.enabledBasic P (tri u v x) s(v,x)).card : ℚ) +
      (72 * mass (longTake s(v,x) T) - 39/4*T.card) ≤ 86 := by
  have he := triangle_subset_edges G ((h.feasible.valid _ A.single).subset
    (mem_singleton_self _)) (A.arms h).1
  have h₀ : I.enabledBasic P (tri u v x) s(v,x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨_,_,_,_,W,ht,L,hs⟩ := I.enabledBasic_choice P hi
    exact B.no_high_regular h hinj W ht L hs hy
  rw [h₀,card_empty,Nat.cast_zero]
  linarith only [A.tail_bill h hinj K (hy.trans (A.counts h hinj).2),
    longTake_net h.feasible he D]

theorem lower_bill (hc : 3 ≤ (C.baseTriangles s(u,x)).card)
    (hy : (C.exteriorBases s(u,x)).card ≤ 2) (spoke : Bool) :
    22 + 44 * (𝔼 c, 𝔼 σ, ((K.payFull s(v,x) σ c).card : ℚ)) +
      Credits.highSmall spoke (C.exteriorBases s(u,x)).card ≤ 86 := by
  linarith only [A.tail_bill h hinj K hc,Credits.high_small_price spoke _ hy]

end MultipleLengths
end
end Tuza.ColorPlan
