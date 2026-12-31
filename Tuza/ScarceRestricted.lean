import Tuza.ScarceAssign
import Tuza.LocalRestricted

/-! # Sole restricted transfer at a large priority C site

The priority site retains the two crossings on tails and the side
crossing on heads. The joint ticket handles the outstanding activation.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t n : Sym2 V}
    {u v w x y z α β γ : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {I : Type*} [Fintype I] [DecidableEq I]
    {side : Bool} {K : C.BlockKit}
open Tuza.Requests

include h hi in
theorem Scarce.C_joint (A : C.Scarce S f g m) (K : C.BlockKit)
    (hg : 4 ≤ (C.exteriorOptions g).card) (hm : C.fullTriangles m = ∅) :
    K.WeakPlan S f noDuty 80 := by
  refine A.assemble h (K.no_bid S f) (A.two_cross h K hm) (C.no_lights S) true
    (.inl rfl) ?_ (fun _ _ _ _ _ hh => hh)
    (fun _ _ _ _ ho => False.elim (A.C_no_base h hi (by omega) ho.2)) (by norm_num)
  intro T ht
  exact False.elim (notMem_empty _ (hm ▸ base_sub_full h.feasible C m (mem_exteriorBases.mp ht).1))

include h hi in
theorem Scarce.C_restricted (A : C.Scarce S f g m) (K : C.BlockKit)
    (hg : 4 ≤ (C.exteriorOptions g).card) (hm : C.fullTriangles m = ∅)
    (D : C.ShortMixed u x α y e f r)
    (L : Light C u x z side) (hz : z ≠ α) (i : I) (U : Tuza.Requests.Purchase I V)
    (hu : z = y → keep U α x y) :
    ∃ (B : Tuza.Requests.Purchase I V) (P : K.WeakRule S f noDuty 80),
      (∀ s, Cut.Reads 8 (fun c => (B true s c).card)) ∧
      bill B + 80 ≤ 14 + 28 + 27/4 + 86 ∧
      (∀ coin s c, Duties (U coin s c ∪ B coin s c) u x α z e f r side coin c
        (coin = true)) ∧
      ∀ π s c σ T p k, C.Incidence S T p k → (p = f → C.BasicKey p k → k = r) →
        ¬ K.secured true σ c T →
        ¬ Disjoint T (P.heads π c ∪ (U true s c ∪ B true s c)) ∨ T ∈ P.lights := by
  obtain ⟨P⟩ := (A.C_joint h hi K hg hm).rule
  obtain ⟨B,hlocal,hb,hp⟩ := restricted_local h D L hz (.priorityC false) i U (fun he _ => hu he)
  have hpay (coin s c) :
      Duties (U coin s c ∪ B coin s c) u x α z e f r side coin c (coin = true) := by
    have hv : (adjusted (.priorityC false)).policy.granted coin (s i) ↔ coin = true := by
      cases coin
      · simp [adjusted,Policy.granted,Policy.fullHead,Policy.portion]
      exact ⟨fun _ => rfl,fun _ => (s i).isLt⟩
    rw [← hv]
    exact hp coin s c
  refine ⟨B,P,hlocal,?_,hpay,?_⟩
  · change bill B + (-6) ≤ _ at hb
    linarith only [hb]
  intro π s c σ T p k H hr hn
  by_cases hrequest : p = f ∧ C.BasicKey p k
  · obtain ⟨rfl,hk⟩ := hrequest
    obtain rfl := hr rfl hk
    obtain ⟨ht,_,_,hf,a,ha,t,_,htk,rfl⟩ := H
    obtain rfl := C.exterior_tag htk hk.1
    have ht' := D.triangle h.feasible
    rw [insert_comm] at ht'
    obtain rfl := partner_of_same_red ht ht'
    have hc : act a p c :=
      ⟨Bool.eq_false_iff.mpr fun hh => hn ⟨a,by simp,.inl ⟨ha,hh⟩⟩,
       Bool.eq_false_iff.mpr fun hh => hn ⟨p,by simp,.inl ⟨hf,hh⟩⟩⟩
    obtain ⟨v,hv,ht⟩ := (hpay true s c).2.2 rfl hc
    exact .inl (not_disjoint_iff.mpr ⟨v,by rw [insert_comm]; exact ht,mem_union_right _ hv⟩)
  rcases P.payHead π c σ T p k H (fun he hb => (hrequest ⟨he,hb⟩).elim) hn with hq|hq
  · have hm : p ∈ T := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := H; simp
    exact .inl (not_disjoint_iff.mpr ⟨p,hm,mem_union_left _ hq⟩)
  exact .inr hq


end
end Tuza.ColorPlan

