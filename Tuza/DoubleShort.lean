import Tuza.ShortBasePrice

/-! # The actual two demands at a U₂ single (§15)
There are two long basic designations with single partners. No long
base survives. On tails the short edge uses at most three tip tests. -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


theorem take_full (hf : IsFeasible (triangles G) F) (he : e ∈ G.edgeSet)
    (hn : (C.fullTriangles e).card ≤ 3) :
    ∃ buy : (V → Bool) → Finset (Sym2 V),
      (∀ c, ∀ p ∈ C.blue, ∀ r, C.Red r → {e,p,r} ∈ triangles G → act e p c → e ∈ buy c) ∧
      44 * (𝔼 c, ((buy c).card : ℚ)) ≤ 77/4 := by
  let R := C.fullTriangles e
  have hT (x : R) : ∃ p ∈ x.val, C.Trial e p := by
    obtain ⟨ht,p,hp,r,hr,hx⟩ := C.mem_fullTriangles.mp x.property
    rw [hx] at ht ⊢
    exact ⟨p,by simp,hp,r,hr,ht⟩
  choose k hm hk using hT
  let B := R.attach.image k
  have hr : C.Tests e B := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact hk x
  have hb : B.card ≤ 3 := card_image_le.trans (by simpa [R] using hn)
  let buy := fun c => if longTake e B c then ({e} : Finset _) else ∅
  refine ⟨buy,?_,?_⟩
  · intro c p hp r hred ht ha
    let x : R := ⟨{e,p,r},C.mem_fullTriangles.mpr ⟨ht,p,hp,r,hred,rfl⟩⟩
    have hx : k x ∈ ({e,p,r} : Finset _) := hm x
    have hw : Cut.same c (k x) = false := by
      rw [mem_insert,mem_insert,mem_singleton] at hx
      rcases hx with he'|hp'|hr'
      · rw [he']; exact ha.1
      · rw [hp']; exact ha.2
      exact False.elim (C.red_out hf hred (hr' ▸ (mem_sdiff.mp (hk x).blue).1))
    have hh : longTake e B c := ⟨k x,mem_image_of_mem _ (mem_attach _ x),ha.1,hw⟩
    simp [buy,hh]
  have heq : (𝔼 c, ((buy c).card : ℚ)) = mass (longTake e B) := by
    apply expect_congr rfl
    intro c _
    by_cases hh : longTake e B c <;> simp [buy,hh]
  rw [heq]
  have hn := (longTake_bound hf he hr).trans (sub_le_sub_left
    (Credits.halfPow_anti (Nat.succ_le_succ hb)) _)
  norm_num [halfPow] at hn
  linarith

namespace MultipleLengths
variable (L : C.MultipleLengths u v x)
    (A : C.ShortSpoke (tri u v x) s(v,x) s(u,x) a r i)
include L h

theorem short_tail (hc : (C.baseTriangles s(u,x)).card = 2) :
    ∃ buy : (V → Bool) → Finset (Sym2 V),
      (∀ c, ∀ p ∈ C.blue, ∀ r, C.Red r → {s(u,x),p,r} ∈ triangles G →
         act s(u,x) p c → s(u,x) ∈ buy c) ∧
      44 * (𝔼 c, ((buy c).card : ℚ)) ≤ 77/4 := by
  have hs := (h.feasible.valid _ L.single).subset (mem_singleton_self _)
  refine take_full h.feasible (triangle_subset_edges G hs (L.arms h).2.1) ?_
  have hh : C.fullTriangles s(u,x) ⊆ C.basicTriangles s(u,x) ∪ C.baseTriangles s(u,x) :=
    fun _ ht => mem_union.mpr (L.short_list ht)
  refine (card_le_card hh).trans ((card_union_le _ _).trans ?_)
  rw [L.short,hc]

include A hinj

theorem double_lists :
    C.baseTriangles s(v,x) = ∅ ∧
    ∃ T R p q s t, C.CommonContact (tri u v x) T s(v,x) p s ∧
      C.CommonContact (tri u v x) R s(v,x) q t ∧ s ∉ extended G F ∧ t ∉ extended G F ∧
      p ≠ q ∧ s ≠ t ∧ C.basicTriangles s(v,x) = {{s(v,x),p,s},{s(v,x),q,t}} := by
  have hh : tri u v x = {s(v,x),s(u,x),s(u,v)} := by
    rw [book_sides]; ext; simp; tauto
  have Gt := A.added_giant h hh L.gap A.second A.diff.symm (card_pos.mp (by
    have := L.bases; omega))
  refine ⟨Gt.two_short_no_long h hinj L.bases,?_⟩
  obtain ⟨W,Z,hne,he⟩ := card_eq_two.mp L.two
  obtain ⟨hW,p,hp,s,hs,rfl⟩ := C.mem_basicTriangles.mp
    (show W ∈ C.basicTriangles s(v,x) by rw [he]; simp)
  obtain ⟨hZ,q,hq,t,ht,rfl⟩ := C.mem_basicTriangles.mp
    (show Z ∈ C.basicTriangles s(v,x) by rw [he]; simp)
  obtain ⟨T,hT,hn,hpT⟩ := Gt.giant h hp hs hW
  obtain ⟨R,hR,hn',hqR⟩ := Gt.giant h hq ht hZ
  refine ⟨T,R,p,q,s,t,⟨L.single,hT,hn.symm,A.first,hpT,.inl hs,hW⟩,
    ⟨L.single,hR,hn'.symm,A.first,hqR,.inl ht,hZ⟩,hs,ht,?_,?_,he⟩
  · exact contact_partner_ne hW hZ hne rfl rfl
  rintro rfl
  exact hne (contact_of_same_red hW hZ rfl rfl)

end MultipleLengths
end
end Tuza.ColorPlan
