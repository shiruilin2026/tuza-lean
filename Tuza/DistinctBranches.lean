import Tuza.Branch
import Tuza.Through

/-!
# Inputs from opposite ends of a shared contact (§3.2)

A shared input would give a shared base. Uniqueness of the opposite
input would then give a second shared base, although only one candidate
on either side can share its base. For a common target the inputs from
opposite sides must therefore meet, and the source bases must be apart.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}

/-- Among selected sources the closing determines the base. -/
theorem Calls.same_input {f g d : Sym2 V} (hf : C.Calls f d) (hg : C.Calls g d)
    (h : IsFeasible (triangles G) F) (hinj : C.DistinctInputs) : f = g := by
  obtain ⟨a,ha,hfa,hda⟩ := hf
  obtain ⟨b,hb,hgb,hdb⟩ := hg
  have hab : a = b := by
    by_contra hn
    exact disjoint_left.mp (hinj ha hb hn) hda hdb
  subst b
  obtain ⟨haO,hac⟩ := mem_filter.mp (C.ordinary ha)
  have hc := (h.valid _ (mem_sdiff.mp haO).1).fixed_card (triangles_triple G)
  rw [ite_eq_left hac] at hc
  exact card_le_one.mp (by omega : (fixedEdges a).card ≤ 1) _ hfa _ hgb

/-- Two distinct inputs sharing a vertex cannot have sources with a
common base endpoint, since the corresponding spoke would be shared. -/
theorem Calls.bases_apart {f g d e : Sym2 V} (hf : C.Calls f d) (hg : C.Calls g e)
    (h : IsFeasible (triangles G) F) (hne : d ≠ e) (hm : ¬ Apart d e) : Apart f g := by
  unfold Apart at hm
  push Not at hm
  obtain ⟨v,hvd,hve⟩ := hm
  obtain ⟨a,ha,hfa,hda⟩ := hf
  obtain ⟨b,hb,hgb,heb⟩ := hg
  obtain ⟨haO,hac⟩ := mem_filter.mp (C.ordinary ha)
  obtain ⟨hbO,hbc⟩ := mem_filter.mp (C.ordinary hb)
  have haF := (mem_sdiff.mp haO).1
  have hbF := (mem_sdiff.mp hbO).1
  have hva := h.valid _ haF
  have hvb := h.valid _ hbF
  have hab : a ≠ b := by
    rintro rfl
    exact hne (card_le_one.mp (hva.closings_card hac) _ hda _ heb)
  intro u huf hug
  exact disjoint_left.mp (h.disjoint haF hbF hab)
    (hva.base_to_tip hac hfa hda huf hvd).2 (hvb.base_to_tip hbc hgb heb hug hve).2

namespace Branch

variable {S T : Finset (Sym2 V)} {s₀ : S} {t₀ : T}
  {p : S → Finset (Sym2 V)} {q : T → Finset (Sym2 V)}
  {κ f r d : S → Sym2 V} {ℓ g a e : T → Sym2 V}
  (A : C.Branch S s₀ p κ f r d) (Y : C.Branch T t₀ q ℓ g a e)
  (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
  (hw : p s₀ = q t₀) (hne : S ≠ T)

include A in
theorem other_candidate (hf : IsFeasible (triangles G) F) (i : S) :
    ∃ j ≠ s₀, i ≠ j := by
  have hc := triangles_triple G _ ((hf.valid _ A.single).subset (mem_singleton_self S))
  have hn : ¬ (univ : Finset S) ⊆ {s₀,i} := by
    intro hs
    have hl := (card_le_card hs).trans card_le_two
    rw [card_univ,Fintype.card_coe,hc] at hl
    omega
  obtain ⟨j,_,hj⟩ := not_subset.mp hn
  rw [mem_insert,mem_singleton,not_or] at hj
  exact ⟨j,hj.1,Ne.symm hj.2⟩

include A Y h hinj hw hne in
theorem distinct_inputs (i : S) (hi : i ≠ s₀) (j : T) (hj : j ≠ t₀) :
    d i ≠ e j := by
  obtain ⟨u,v,w,x,y,J,hs,ht,_,_⟩ :=
    classify_conflicts h A.single Y.single hne A.trans Y.trans hw
  have demand (m : S) (hm : m ≠ s₀) (n : T) (hn : n ≠ t₀) (he : d m = e n) :
      m.val = s(u, x) := by
    have call := Y.calls n hn
    rw [← he] at call
    have hfg := (A.calls m hm).same_input call h.feasible hinj
    have hem : f m ∈ p m := by simp [A.eq]
    have hen : f m ∈ q n := by rw [hfg,Y.eq]; simp
    exact (J.transversal_shared_partner h A.trans Y.trans hs ht rfl hw.symm hm hn
      (mem_sdiff.mp (A.blue m)).1 hem hen).1
  intro he
  obtain ⟨m,hm,him⟩ := A.other_candidate h.feasible i
  obtain ⟨n,hn,hjn⟩ := Y.other_candidate h.feasible j
  have hp := (Y.paired j hj n hn hjn).1
  rw [← he] at hp
  have he' := Paired.unique h.feasible (A.paired i hi m hm him).1 hp
  exact him (Subtype.ext ((demand i hi j hj he).trans (demand m hm n hn he').symm))

include A Y h hinj hw hne in
theorem same_target (i : S) (hi : i ≠ s₀) (j : T) (hj : j ≠ t₀)
    (b : PageGroup (Sym2 V)) (hb : b ∈ books F)
    (hdi : d i ∈ C.zone b) (hej : e j ∈ C.zone b) :
    ¬ Apart (d i) (e j) ∧ Apart (f i) (g j) := by
  have hn : ¬ Apart (d i) (e j) := by
    intro hopp
    obtain ⟨m,hm,him⟩ := A.other_candidate h.feasible i
    have hpair : C.Paired (d i) (e j) := ⟨hopp,b,hb,hdi,hej⟩
    exact A.distinct_inputs Y h hinj hw hne m hm j hj
      (Paired.unique h.feasible (A.paired i hi m hm him).1 hpair)
  exact ⟨hn,(A.calls i hi).bases_apart (Y.calls j hj) h.feasible
    (A.distinct_inputs Y h hinj hw hne i hi j hj) hn⟩

end Branch
end Tuza.ColorPlan
