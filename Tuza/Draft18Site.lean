import Tuza.Draft18Rows
import Tuza.SharedTicketsSites

/-! # A concrete Section 17 site for the mixed register

All three contacts are retained as graph triangles. The ticket sum
is exactly 15, and the upper count of the two direct short purchases
depends on at most twelve bits.
-/
namespace Tuza.ColorPlan.ThirdSpoke
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {u v w x y z : V} {e f g p r t d l : Sym2 V}
    (h : IsOptimal (triangles G) F)
    (H : C.ThirdSpoke u v x z d)
    (K : C.SideBase (tri u v x) s(u,v) s(v,x) p l t)
    (ho : t ∉ extended G F)

def tally18 (C : ColorPlan G F) (u v x z : V) (p : Sym2 V) : C.MarkTally :=
  fun _ _ c => (short18 u v x z p c).card

theorem local18 (C : ColorPlan G F) (u v x z : V) (p : Sym2 V) :
    C.MarkBound (pre18 C u v x z p) (tally18 C u v x z p) 12 1 :=
  MarkBound.exact_size (fun _ => (shortSpoke_local _ _ _ _ _ _).map Finset.card)

def charge18 (P : C.TicketSite (tri u v x)) : ℚ := ∑ j, (P.request j).role.rate

structure Linked18 (C : ColorPlan G F) (u v x z : V) (p t : Sym2 V)
    (P : C.TicketSite (tri u v x)) : Prop where
  shared : ∃ j, (P.request j).Conditional18 s(u,x) s(u,z) s(x,z) s(v,x) s(v,z)
  short : ∃ j, (P.request j).Conditional18 s(v,x) p t s(v,x) s(v,z)
  applies : ∀ X : C.MarkBuy, (∀ σ c, short18 u v x z p c ⊆ X true σ c) →
    ∀ j, (P.request j).local18 X
  charge : charge18 (u := u) (v := v) (x := x) P = 15
  conditional : ∀ j, (P.request j).role = .both

include h H in
theorem spoke18 : C.BasicSpoke s(v,x) {s(v,x),s(v,z),s(x,z)} := by
  refine ⟨?_,_,_,H.spoke,H.red.out,rfl⟩
  have hv := triangle_subset_edges G
    ((h.feasible.valid _ H.lengths.single).subset (mem_singleton_self _)) H.lengths.second
  rw [← book_sides]
  exact triangle_mem G hv H.red.adj (H.spoke.adj h.feasible).symm

include h H K ho in
theorem site18 :
    ∃ P : C.TicketSite (tri u v x), Linked18 C u v x z p t P := by
  obtain ⟨N,hN,hn⟩ := H.sharedRow18
  obtain ⟨M,hM,hm⟩ := H.shortRow18 h K ho
  have hmem : N.demand ∈ tri u v x := hN.demand.symm ▸ H.lengths.last
  have hm' : M.demand ∈ tri u v x := hM.demand.symm ▸ H.lengths.second
  have hne : M.demand ≠ N.demand := by rw [hM.demand,hN.demand]; exact H.lengths.gm
  have hc : N.contact ≠ M.contact := by
    intro he
    exact hne (N.own_demand h.feasible H.lengths.single hm' (he.symm ▸ M.mem_demand))
  let A : Finset (Finset (Sym2 V)) := {N.contact,M.contact}
  let R (a : A) := if a.val = N.contact then N else M
  have hid (a : A) : (R a).contact = a.val := by
    rcases mem_insert.mp a.property with hp|hp
    · simp [R,hp]
    simp [R,mem_singleton.mp hp,hc.symm]
  have hel (a : A) : R a = N ∨ R a = M := by unfold R; split <;> simp
  have hr (a : A) : (R a).role = .both := by
    rcases hel a with ha|ha <;> rw [ha]
    · exact hN.role
    exact hM.role
  let P : C.TicketSite (tri u v x) :=
    ⟨H.lengths.single,A,R,hid,by
      intro a
      rcases hel a with ha|ha <;> rw [ha]
      · exact hmem
      exact hm',by
      intro a b _ _ he
      rcases hel a with ha|ha <;> rcases hel b with hb|hb <;>
        rw [ha,hb] at he ⊢
      · exact (hne he.symm).elim
      exact (hne he).elim⟩
  refine ⟨P,⟨?_,?_,?_,?_,hr⟩⟩
  · let a : A := ⟨N.contact,mem_insert_self _ _⟩
    refine ⟨a,?_⟩
    change (R a).Conditional18 _ _ _ _ _
    simpa [R,a] using hN
  · let a : A := ⟨M.contact,by simp [A]⟩
    refine ⟨a,?_⟩
    change (R a).Conditional18 _ _ _ _ _
    simpa [R,a,hc.symm] using hM
  · intro X hx j
    change (R j).local18 X
    rcases hel j with ha|ha <;> rw [ha]
    · exact hn _
    exact hm X hx
  change (∑ j : A, (R j).role.rate) = _
  simp only [hr,TicketRole.rate,sum_const,card_univ,Fintype.card_coe,A,card_pair hc]
  norm_num

include h H K in
theorem comparison18 {P : C.TicketSite (tri u v x)} (L : Linked18 C u v x z p t P)
    {net : ℝ} (hn : net ≤ 51/4) :
    22 + C.tallyWeight (tally18 C u v x z p) + (charge18 P : ℝ) + net ≤ 86 := by
  have hs := (H.lengths.short_cost h H.third H.red.out K (H.spoke18 h).1 H.lengths.last
    H.lengths.gm H.third.triangle).2
  have hw : 116 * (𝔼 c, ((short18 u v x z p c).card : ℝ)) ≤ (145 : ℝ)/4 := by
    simpa [short18,Fintype.expect_eq_sum_div_card] using (Rat.cast_le (K := ℝ)).mpr hs
  simp only [tallyWeight,tally18,Fintype.expect_const,L.charge,Rat.cast_ofNat]
  linarith only [hn,hw]

end
end Tuza.ColorPlan.ThirdSpoke
