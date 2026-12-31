import Tuza.RegularBalance

/-! # Book tests and the conditional cost of one mark

A demand may skip a crossing payment only when every book contact
is already covered by its noncrossing partner or by a block. With
one mark, the paid matching gives a baseline one third on active
outcomes. Balanced outcomes are paid in full.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Credits (bit halfPow)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y t : V} {e f r : Sym2 V} {A T : Finset (Sym2 V)} {i : C.B}
    (h : IsFeasible (triangles G) F)

theorem OrdinarySpoke.blue (H : C.OrdinarySpoke f) : f ∈ C.blue := C.nonbase_blue H.nonbase

theorem Trial.red_same (ht : {e,f,r} ∈ triangles G) {c : V → Bool}
    (he : Cut.same c e = false) (hf : Cut.same c f = false) : Cut.same c r = true := by
  obtain ⟨g,hg,hg'⟩ := Cut.noncrossing ht c
  rw [mem_insert,mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl|rfl <;> simp_all

omit [Fintype V] in
theorem Pass.insert_iff {c : V → Bool} :
    Pass e (insert f A) c ↔ Pass e A c ∧ Cut.same c f = true := by
  simp only [Pass,forall_mem_insert]
  tauto

theorem Pass.insert_chance (H : C.Tests e A) (D : C.Trial e f)
    (h : IsFeasible (triangles G) F) (he : e ∈ G.edgeSet) :
    halfPow (A.card + 2) ≤ 𝔼 c : V → Bool, bit (Pass e (insert f A) c) :=
  (Credits.halfPow_anti (Nat.succ_le_succ (card_insert_le _ _))).trans
    ((H.insert D).chance h he)

theorem mark_chance (H : C.Tests e A) (h : IsFeasible (triangles G) F)
    (ht : {e,f,r} ∈ triangles G) (hr : r ∈ C.zone i.val) (hf : f ∉ A) :
    halfPow (A.card + 4) ≤ 𝔼 c : V → Bool,
      bit (Pass e A c ∧ Cut.same c f = false ∧ C.Balanced i.val c) := by
  obtain ⟨a,b,u,rfl,rfl,rfl,hq⟩ := named_contact ht rfl
  obtain ⟨p,q,D⟩ := complement h i.property hr
  obtain ⟨hab,_,hua⟩ := tri_distinct (hq ▸ ht : tri a b u ∈ triangles G)
  exact D.chance h H hab hua.symm hf

namespace BlockKit
variable (K : C.BlockKit)

def secured (coin : Bool) (σ : C.B → Fin 3) (c : V → Bool) (T : Finset (Sym2 V)) :=
  ∃ f ∈ T, (f ∈ C.blue ∧ Cut.same c f = true) ∨ f ∈ K.buy coin σ c

def skip (coin : Bool) (e : Sym2 V) (A : Finset (Sym2 V))
    (σ : C.B → Fin 3) (c : V → Bool) : Prop :=
  Pass e A c ∧ ∀ T, C.BookContact e T → K.secured coin σ c T

def chance (coin : Bool) (e : Sym2 V) (A : Finset (Sym2 V)) :=
  𝔼 c : V → Bool, 𝔼 σ, bit (K.skip coin e A σ c)

theorem pass_bound {coin : Bool} {P : (V → Bool) → Prop} {u : ℚ}
    (hw : u ≤ 𝔼 c : V → Bool, bit (P c))
    (hp : ∀ c, P c → ∀ σ, K.skip coin e A σ c) : u ≤ K.chance coin e A := by
  refine hw.trans (expect_le_expect fun c _ => le_expect univ_nonempty fun σ _ => ?_)
  exact Credits.bit_le fun hc => hp c hc σ

include h

theorem exterior_bound (coin : Bool) (H : C.Tests e A) (he : e ∈ G.edgeSet)
    (B : C.OneBook e) : halfPow (A.card + 2) ≤ K.chance coin e A := by
  by_cases hb : ∃ T, C.BookContact e T
  · obtain ⟨T,ht⟩ := hb
    obtain ⟨ht',f,hf,r,hr,rfl,_⟩ := (book_contact_iff h).mp ht
    refine K.pass_bound (Pass.insert_chance H ⟨hf,r,hr,ht'⟩ h he) ?_
    intro c hc σ
    obtain ⟨hc,hf'⟩ := Pass.insert_iff.mp hc
    exact ⟨hc,fun U hU => ⟨f,by rw [B U _ hU ht]; simp,.inl ⟨hf,hf'⟩⟩⟩
  refine K.pass_bound ((Credits.halfPow_anti (by omega : A.card + 1 ≤ A.card + 2)).trans
    (H.chance h he)) ?_
  exact fun _ hc _ => ⟨hc,fun T ht => (hb ⟨_,ht⟩).elim⟩

theorem marks_head (H : C.Tests e A) (he : e ∈ G.edgeSet) (B : C.MarkedOnly e) :
    halfPow (A.card + 1) ≤ K.chance true e A := by
  refine K.pass_bound (H.chance h he) ?_
  intro c hc σ
  refine ⟨hc,?_⟩
  intro T ht
  obtain ⟨ht,f,r,hf,hr,rfl⟩ := B T ht
  cases hv : Cut.same c f with
  | true => exact ⟨_,by simp,.inl ⟨hf.blue,hv⟩⟩
  | false => exact ⟨_,by simp,.inr (K.paid_head h σ hr (Trial.red_same ht hc.1 hv))⟩

theorem marks_paid (H : C.Tests e A) (he : e ∈ G.edgeSet) (he' : e ∈ C.blue)
    (B : C.PaidMarks e) (coin : Bool) : halfPow (A.card + 1) ≤ K.chance coin e A := by
  obtain ⟨b,hb,hi,hpaid⟩ := B
  refine K.pass_bound (H.chance h he) ?_
  intro c hc σ
  refine ⟨hc,?_⟩
  intro T ht
  obtain ⟨r,hr,hb'⟩ := hpaid T ht
  obtain ⟨hm,hz⟩ := mem_inter.mp hb'
  obtain ⟨ht,f,hf,t,_,rfl,_⟩ := (book_contact_iff h).mp ht
  have hro := C.red_out h (r := r) (.inr hm)
  have hre : r ≠ e := fun hr' => hro (hr'.symm ▸ (mem_sdiff.mp he').1)
  have hrf : r ≠ f := fun hr' => hro (hr'.symm ▸ (mem_sdiff.mp hf).1)
  rw [mem_insert,mem_insert,mem_singleton] at hr
  obtain rfl := (hr.resolve_left hre).resolve_left hrf
  cases hv : Cut.same c f with
  | true => exact ⟨_,by simp,.inl ⟨hf,hv⟩⟩
  | false => exact ⟨r,by simp,.inr (K.paid σ ⟨b,hb⟩ hz (triangle_subset_edges G ht (by simp))
      (Trial.red_same ht hc.1 hv) (.inr (.inl hi)))⟩

theorem mark_point (B : C.OneBook e) (ht : C.BookContact e {e,f,r})
    (htri : {e,f,r} ∈ triangles G) (hf : f ∈ C.blue) (hr : r ∈ C.zone i.val)
    (c : V → Bool) :
    1/3 * bit (Pass e A c) + 2/3 * bit (Pass e (insert f A) c) +
        2/3 * bit (Pass e A c ∧ Cut.same c f = false ∧ C.Balanced i.val c) ≤
      𝔼 σ, bit (K.skip false e A σ c) := by
  rw [Pass.insert_iff]
  have hwin (σ) (hp : Pass e A c) (hw : Cut.same c f = true ∨ r ∈ K.buy false σ c) :
      K.skip false e A σ c := by
    refine ⟨hp,?_⟩
    intro U hu
    rw [B U _ hu ht]
    rcases hw with hv|hv
    · exact ⟨f,by simp,.inl ⟨hf,hv⟩⟩
    exact ⟨r,by simp,.inr hv⟩
  by_cases hp : Pass e A c
  case neg =>
    simp only [hp,false_and,Credits.bit_no (not_false),mul_zero,add_zero]
    exact le_expect univ_nonempty fun _ _ => Credits.bit_nonneg _
  have hrg := C.zone_edge h (mem_filter.mp (C.sub i.property)).1 hr
  cases hv : Cut.same c f with
  | true =>
    apply le_expect univ_nonempty
    intro σ _
    rw [Credits.bit_yes (hwin σ hp (.inl hv))]
    norm_num [hp,bit]
  | false =>
    have hx := Trial.red_same htri hp.1 hv
    by_cases hb : C.Balanced i.val c
    · apply le_expect univ_nonempty
      intro σ _
      rw [Credits.bit_yes (hwin σ hp (.inr (K.paid σ i hr hrg hx (.inr (.inr hb)))))]
      norm_num [hp,hb,bit]
    have hh := K.third false i hr hrg hx
    refine le_trans ?_ (hh.trans (expect_le_expect fun σ _ =>
      Credits.bit_le fun hm => hwin σ hp (.inr hm)))
    norm_num [hp,hb,bit]

end BlockKit
end
end Tuza.ColorPlan
