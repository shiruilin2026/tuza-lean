import Tuza.WeakPartners
import Tuza.BookCorners

/-! # Four outside tips cannot be carried by a single book (§14) -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {P Q : PageGroup (Sym2 V)}

structure TipBook (C : ColorPlan G F) (e : Sym2 V) (u : V) (P : PageGroup (Sym2 V)) : Prop where
  book : P ∈ books (F \ C.B)
  data : ∃ f r, {e,f,r} ∈ triangles G ∧ f ∈ support P ∧ f ∉ core (F \ C.B) ∧
    r ∉ extended G F ∧ u ∈ f ∧ u ∈ r

theorem TipBook.on_book (A : C.TipBook e u P) : OnGroup P u := by
  obtain ⟨f,_,_,hf,_,_,hu,_⟩ := A.data
  exact ⟨_,hf,hu⟩

include h

theorem TipBook.same (A : C.TipBook e u P) (B : C.TipBook f v Q)
    (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hne : e ≠ f) (huv : u ≠ v) : P = Q := by
  obtain ⟨b,r,ht,hb,hn,hr,hub,hur⟩ := A.data
  obtain ⟨d,t,hw,hd,hm,hk,hvd,hvt⟩ := B.data
  have hx : C.Tag r r := .inl ⟨hr,rfl⟩
  have hy : C.Tag t t := .inl ⟨hk,rfl⟩
  have hrt : r ≠ t := by
    rintro rfl
    exact huv (C.tagged_tip_unique h.feasible hs he hf ht hw hx hub hur hvd hvt)
  have hb' : C.OrdinarySpoke b := ⟨_,A.book,hb,hn⟩
  have hd' : C.OrdinarySpoke d := ⟨_,B.book,hd,hm⟩
  obtain ⟨H,ho,hsub,hr',ht',hdis,_⟩ := C.expose_opposite h hs he hf hne ht hw
    hb'.nonbase hd'.nonbase hx hy hrt
  have hp := (mem_filter.mp A.book).1
  have hdP := ho.same_spoke_book (triangles_triple G) (hsub (C.single_ordinary hs))
    he hf ht hw hdis hr' ht' (hb'.off_core ho.feasible hsub)
    (hd'.off_core ho.feasible hsub) (hsub hp) hb
  exact h.feasible.owner (mem_sdiff.mp hp).1 (mem_sdiff.mp (mem_filter.mp B.book).1).1 hdP hd

theorem tip_book (hs : {S} ∈ F) (he : s(a,x) ∈ S)
    (hn : ¬C.HasSingleContact S s(a,x)) (hu : u ∈ C.basicTips a x) :
    ∃ P, C.TipBook s(a,x) u P := by
  have ht := C.basic_tip_triangle.mp hu
  obtain ⟨ht,f,r,hf,hr,heq⟩ := (spoke_or_partner h hs he ht).resolve_right
    (fun hw => hn ⟨_,ht,hw⟩)
  have W : C.BasicTipKey a x u r := ⟨ht,hr,f,hf.nonbase,heq⟩
  obtain ⟨P,hP,hpf,hfn⟩ := hf
  exact ⟨P,hP,_,_,heq ▸ ht,hpf,hfn,hr,W.openTip.ends heq⟩


set_option maxHeartbeats 750000 in
theorem disjoint_designation (hs : {tri a x y} ∈ F)
    (hl : C.basicSize s(a,x) = 2) (hr : C.basicSize s(x,y) = 2)
    (hd : Disjoint (C.basicTips a x) (C.basicTips y x)) :
    C.HasSingleContact (tri a x y) s(a,x) ∨ C.HasSingleContact (tri a x y) s(x,y) := by
  by_contra! hn
  have he : s(a,x) ∈ tri a x y := by simp [tri]
  have hf : s(y,x) ∈ tri a x y := by rw [Sym2.eq_swap]; simp [tri]
  have hne : s(a,x) ≠ s(y,x) := by
    have ht := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
    simp only [ne_eq,Sym2.eq_iff]
    grind only
  have h₁ : (C.basicTips a x).card = 2 := (C.card_basicTips a x).trans hl
  have h₂ : (C.basicTips y x).card = 2 := by
    rw [C.card_basicTips,Sym2.eq_swap]; exact hr
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (C.basicTips a x).card)
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (C.basicTips y x).card)
  have hn' : ¬ C.HasSingleContact (tri a x y) s(y,x) := by rw [Sym2.eq_swap]; exact hn.2
  obtain ⟨P,A⟩ := tip_book h hs he hn.1 hu
  obtain ⟨Q,B⟩ := tip_book h hs hf hn' hv
  obtain rfl := A.same h B hs he hf hne fun hh => disjoint_left.mp hd hu (hh.symm ▸ hv)
  obtain ⟨b,r,ht,hb,_⟩ := A.data
  obtain ⟨z,hze,hzb⟩ := common_vertex_in_triangle ht (by simp : s(a,x) ∈ _) (by simp : b ∈ _)
  let U := C.basicTips a x ∪ C.basicTips y x
  have hout {p q : V} (hp : s(p,q) ∈ tri a x y) (hz : z ∈ C.basicTips p q) : False := by
    obtain ⟨k,H⟩ := C.mem_basicTips.mp hz
    obtain ⟨w,_,heq⟩ := H.2.2
    obtain ⟨hw,hk⟩ := H.openTip.ends heq
    exact C.tip_outside h.feasible hs hp (heq ▸ H.1) (k := k) (.inl ⟨H.2.1,rfl⟩)
      hw hk ⟨_,by simpa using he,hze⟩
  have hzu : z ∉ U := fun hz => (mem_union.mp hz).elim (hout he) (hout hf)
  have hcard : (insert z U).card = 5 := by
    rw [card_insert_of_notMem hzu,show U = C.basicTips a x ∪ C.basicTips y x from rfl,card_union_of_disjoint hd,h₁,h₂]
  have hall : ∀ t ∈ insert z U, OnGroup P t := by
    intro t ht
    rcases mem_insert.mp ht with rfl|hm
    · exact ⟨b,hb,hzb⟩
    rcases mem_union.mp hm with ha|hy
    · obtain ⟨R,D⟩ := tip_book h hs he hn.1 ha
      obtain rfl := D.same h B hs he hf hne fun hh => disjoint_left.mp hd ha (hh.symm ▸ hv)
      exact D.on_book
    obtain ⟨R,D⟩ := tip_book h hs hf hn' hy
    obtain rfl := A.same h D hs he hf hne fun hh => disjoint_left.mp hd hu (hh.symm ▸ hy)
    exact D.on_book
  obtain ⟨α,β,γ,δ,K⟩ := corners_of_book h.feasible A.book
  have hsub : insert z U ⊆ {α,β,γ,δ} := by
    intro t ht
    simpa only [mem_insert,mem_singleton] using K.on_iff.mp (hall t ht)
  have hh := card_le_card hsub
  have hh' := card_insert_le α ({β,γ,δ} : Finset V)
  have hh'' := card_insert_le β ({γ,δ} : Finset V)
  have hh''' : ({γ,δ} : Finset V).card ≤ 2 := card_le_two
  omega

end
end Tuza.ColorPlan
