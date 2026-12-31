import Tuza.GuardTurn

/-! # Two distant inputs rule out dispensability (§6.4)

Take any witness outside the class of the given contact. One of the
two base contacts uses a third class. Insert the ordinary choice and
the two selected transversal members before attaching that witness.
-/
namespace Tuza.ColorPlan.GuardAt
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R : Finset (Sym2 V)} {m a b r k e f s l t q g d p : Sym2 V}
  (J : C.GuardAt S T m R a b r k) (h : IsOptimal (triangles G) F)
include J h

theorem distant_exchange (L : C.GuardArm T b k f g t q d) (D : C.Distant S T d)
    (he : e ∈ S) (hea : e ≠ a) (hem : e ≠ m)
    (A : C.LooseWitness e p s l) (hkl : k ≠ l) (hlq : l ≠ q) : False := by
  have hnr : Near S T r := near_left J.triad J.first (by simp) (by simp)
  have hns : Near S T s := near_left A.triangle he (by simp) (by simp)
  have hnt : Near S T t := near_right L.triad L.demand (by simp) (by simp)
  have hnp : Near S T p := near_left A.triangle he (by simp) (by simp)
  obtain ⟨H,ho,hsub,hr,hs,ht,hback⟩ := D.expose h J.tag A.tag L.tag hkl L.distinct hlq hnr hns hnt
  obtain ⟨B,hB,hcost,hb,hos,hole⟩ := J.turn L D h.feasible ho.feasible hsub hr ht hback
  have hsB : s ∉ occupied B := by
    intro hm
    have hs' := hos hm
    have hsd : s ≠ d := fun heq => D.far (heq ▸ hns)
    have hsr := (C.tag_separation h.feasible A.tag J.tag hkl.symm).1
    have hst := (C.tag_separation h.feasible A.tag L.tag hlq).1
    simp only [mem_insert] at hs'
    grind only
  have hpB : p ∉ bases B := by
    intro hm
    have hn := C.retain_nonbase ho.feasible hsub (Subset.refl (bases H)) A.partner
    exact (mem_insert.mp (hb hm)).elim (fun heq => D.far (heq ▸ hnp)) hn
  have huse : Disjoint ({e,p,s} : Finset _) (occupied B) ∨ HasPartner B {e,p,s} := by
    refine hB.free_or_partner ?_ hpB
    intro x hx hxo
    have hn := hole e he hea hem
    simp only [mem_insert,mem_singleton] at hx
    grind only
  have hp : IsPacking (triangles G) {{e,p,s}} :=
    (empty_packing _).insert A.triangle (by simp)
  have hmax := ho.free_gain (triangles_triple G) hB hp (by simpa using huse)
  rw [card_singleton] at hmax
  omega

/-- At least one of the two opposite inputs meets a single. -/
theorem input_near {f' g' t' q' d' : Sym2 V}
    (Y : C.GuardArm T b k f g t q d) (Z : C.GuardArm T b k f' g' t' q' d')
    (hne : q ≠ q') (hpair : C.Paired d d') : Near S T d ∨ Near S T d' := by
  by_contra! hn
  obtain ⟨e,he,hea,hem⟩ := J.other_demand h.feasible
  obtain ⟨l,hl,hlk⟩ := (J.regular.lists _ he hem).avoid k
  obtain ⟨p,s,A⟩ := hl.witness
  by_cases heq : l = q
  · exact J.distant_exchange h Z (hpair.symm.distant h.feasible hn.2 hn.1)
      he hea hem A hlk.symm (heq.symm ▸ hne)
  exact J.distant_exchange h Y (hpair.distant h.feasible hn.1 hn.2)
    he hea hem A hlk.symm heq

end Tuza.ColorPlan.GuardAt
