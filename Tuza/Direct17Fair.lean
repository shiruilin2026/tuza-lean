import Tuza.Direct17Tests

/-! ## §17. The two net long prices on the actual joint draw -/
namespace Tuza.ColorPlan.RegularIndex.Direct17
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p b d t r k e l : Sym2 V}
    {u v' x z : V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {X : C.RegularIndex} {i : Fin (singleCount F)} (K : C.BlockKit)


variable (I : Finset (Edges V)) (hf : f ∈ S) (hs : {S} ∈ F)
    (hh : I ⊆ C.basicTriangles f)

include h hf hs hh
theorem pure : Bill C f (fun T _ _ => T ∈ I) (33/4 + 39/4 * I.card) := by
  obtain ⟨U,D,hu,hU⟩ := testers I hh
  let Z := capped f U (longTake f U)
  have he := h.feasible.occupied_edges (IsFeasible.single_sub hs hf)
  refine controlled (fun _ _ => Z)
    (fun _ _ => capped_local (by decide) fun hc => D.take_local.mono (by omega)) ?_ ?_
  · have hi : (U.card : ℚ) ≤ I.card := by exact_mod_cast hu
    simp only [Fintype.expect_const]
    by_cases hc : 3 ≤ U.card
    · simp only [Z,capped,hc,ite_true,Tuza.Requests.cross_price he]
      linarith only [hi,show (3:ℚ) ≤ U.card by exact_mod_cast hc]
    rw [show Z = longTake f U by simp [Z,capped,hc]]
    linarith only [hi,longTake_net h.feasible he D]
  intro w s K σ c T ht hn
  obtain ⟨p,hp,r,rfl⟩ := hU T ht
  have ha := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible hs hf) (D p hp).blue
  exact ⟨by simp,capped_hit (show longTake f U c from ⟨p,hp,ha⟩) ha.1⟩

set_option maxHeartbeats 850000 in
theorem fair (hR : R ∈ C.basicTriangles f)
    (g : JointDraw V → Coin V → Prop) (hg : chance16 g ≤ 1/2) :
    Bill C f (fun T w s => T ∈ I ∨ T = R ∧ g w s) (51/4 + 39/4 * I.card) := by
  obtain ⟨U,D,hu,hU⟩ := testers I hh
  obtain ⟨ht,p,hp,t,ho,rfl⟩ := C.mem_basicTriangles.mp hR
  have he := h.feasible.occupied_edges (IsFeasible.single_sub hs hf)
  have J : C.Trial f p := ⟨C.nonbase_blue hp,t,.inl ho,ht⟩
  let P : JointDraw V × Coin V → Prop := fun w => ¬g w.1 w.2
  have hP : 1/2 ≤ 𝔼 w, bit (P w) := by
    have hb (w : JointDraw V × Coin V) : bit (P w) = 1 - bit (g w.1 w.2) := by
      by_cases hh : g w.1 w.2 <;> norm_num [P,hh]
    simp_rw [hb]
    rw [expect_sub_distrib,Fintype.expect_const,←univ_product_univ,expect_product]
    unfold chance16 at hg
    linarith only [hg]
  refine controlled (fun w s => capped f U (permittedTake f p U P (w,s)))
    (fun _ _ => permitted_local D J P _) ?_ ?_
  · have hv := permitted_local_net h.feasible he D J P hP
    rw [←univ_product_univ,expect_product] at hv
    linarith only [hv,show (U.card : ℚ) ≤ I.card by exact_mod_cast hu]
  intro w s K σ c T hw hn
  have hb := C.single_edge_blue h.feasible hs hf
  rcases hw with hm|⟨rfl,hm⟩
  · obtain ⟨q,hq,r,rfl⟩ := hU T hm
    have ha := BlockKit.unpaid_act hn hb (D q hq).blue
    exact ⟨by simp,capped_hit ((permittedTake_iff P _ _).mpr (.inl ⟨q,hq,ha⟩)) ha.1⟩
  have ha := BlockKit.unpaid_act hn hb J.blue
  exact ⟨by simp,capped_hit ((permittedTake_iff P _ _).mpr
    (.inr ⟨not_not.mpr hm,ha⟩)) ha.1⟩

end
end Tuza.ColorPlan.RegularIndex.Direct17
