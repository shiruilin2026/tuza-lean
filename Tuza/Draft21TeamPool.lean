import Tuza.Draft21TeamBills

namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (L : C.KLabels X.shortMembers)


variable (A : X.DraftFamily K (late X))

open DraftFamily
variable {m : late X} {S : Edges V} {w : JointDraw V}

def reserveY : ℝ := ∑ i : late X, ∑ j : (A.row i).requests,
  ((fund X K A i j : ℝ) - pageCost X L i j)

include h hi in
theorem pagePool :
    ∃ (Y : JointDraw V → Coin V → C.MarkBuy) (z : JointDraw V → Coin V → C.MarkTally),
      (∀ w s, C.MarkBound (Y w s) (z w s) 4 (3 * (late X).card)) ∧
      (𝔼 w, 𝔼 s, C.tallyWeight (z w s)) + reserveY X K L A ≤
        ∑ i, (((defer X K A h hi).route h hi (late_outside X)).credit i : ℝ) ∧
      ∀ i : late X, ∀ T ∈ (A.row i).requests, ∀ w s σ c, onPage X L i T w →
        ¬K.secured true σ c T → ¬Disjoint T (Y w s true σ c) := by
  choose Y z hl hp hc using page_payment X h K L A
  let D w s (i : late X) := MarkBuy.pack (C := C) (fun j => Y i j w s)
  let t w s (i : late X) : C.MarkTally := fun b σ c => ∑ j, z i j w s b σ c
  refine ⟨fun w s => MarkBuy.pack (C := C) (D w s),
    fun w s b σ c => ∑ i, t w s i b σ c,?_,?_,?_⟩
  · intro w s
    have H (i : late X) : C.MarkBound (D w s i) (t w s i) 4 3 := by
      refine (MarkBound.pack (N := fun _ => 1) (fun j => hl i j w s)).relax le_rfl ?_
      simpa using (A.row i).short
    exact (MarkBound.pack (N := fun _ => 3) H).relax le_rfl (by simp [mul_comm])
  · simp only [t,tally_sum,expect_sum_comm,reserveY,←sum_add_distrib]
    refine sum_le_sum fun i _ => le_trans ?_ ((Rat.cast_le (K := ℝ)).mpr (funding X h hi K A i))
    rw [Rat.cast_sum]
    exact sum_le_sum fun j _ => by linarith only [hp i j]
  intro i T ht w s σ c ho hn hd
  have hs : D w s i true σ c ⊆ MarkBuy.pack (C := C) (D w s) true σ c :=
    subset_biUnion_of_mem (fun j => D w s j true σ c) (mem_univ i)
  exact hc i ⟨T,ht⟩ w s σ c ho hn (hd.mono_right
    ((subset_biUnion_of_mem (fun j => Y i j w s true σ c) (mem_univ ⟨T,ht⟩)).trans hs))

/-- Except at the scarce sites, only a fan-long use or a selected page
can be due. The selected page has already been paid inside the list. -/
def clearScarce :=
  ∀ i : late X, ∀ T ∈ (A.row i).requests,
    ∀ S ∈ C.scarceSites, ∀ f e r, C.PriorityJoin S (X.entry i) f e r → T = {f,e,r} →
      ¬C.Dispensable S T ∧ ¬C.FanPriority S f ∧ ¬ C.AtY S f

def onY (i : Fin (singleCount F)) (T : Edges V) :=
  X.Delegates X.fanMembers (fanLaw C) i T

include h hi in
theorem dispatcher (ha : clearScarce X K A) {i : late X} {w s}
    (I : C.Incidence (X.entry i) T e k)
    (hd : due X L (opposite21 X K A h hi) w s i T true)
    (ht : A.Boundary i T) (hr : ¬X.ToRegular i T)
    (hg : ¬ (defer X K A h hi).gate i T true s) :
    onPage X L i T w ∨ onY X i T := by
  obtain ⟨hq,j,hj,d,p,r,J,rfl⟩ := ht
  have hn : j ≠ i.val := (ne_of_mem_of_not_mem i.property hj).symm
  have hm := X.incident_meets (partner J h.feasible)
  have ho : j ∈ X.outsideSites := mem_sdiff.mpr ⟨mem_univ _,fun hz =>
    hr ⟨⟨j,hz⟩,p,d,r,(J.common h.feasible).swap,insert_comm _ _ _⟩⟩
  rcases hd with (⟨_,⟨S,hS,f,g,t,W,he,hh⟩,_⟩|⟨_,m,hme,hne,hx,ht⟩)|⟨_,hx⟩
  · rcases hh with hy|hp|hk
    · have H : S ∈ X.chosenY := mem_filter.mpr ⟨X.main_sub hS,f,hy⟩
      have hn : S ∉ C.scarceSites := fun hs => (ha i _ hq _ hs _ _ _ W he).2.2 hy
      exact .inr ⟨_,mem_sdiff.mpr ⟨H,hn⟩,_,_,_,W,he,hy⟩
    · exact ((ha i _ hq _ hp.1 _ _ _ W he).2.1 hp.2.1).elim
    exact .inl ⟨_,hS,_,_,_,W,he,hk⟩
  · have heq := X.other_unique h I hm hn hx hne
    subst m
    have out : ¬X.Near X.mainGroup j {d,p,r} := by
      rintro ⟨l,hl,hl',hmt⟩
      have he := X.other_unique h (partner J h.feasible) hmt hl (X.incident_meets I) hn.symm
      exact (mem_sdiff.mp i.property).2 ((in_team X).mpr (he ▸ hl'))
    have hu := (ht.resolve_left (by decide)).2.1
    rw [supply,ite_eq_right out,opposite21,(A.ordinary h hi).supply_eq h hi hq
      (apart X hme) hm] at hu
    have hs : ¬X.Near X.mainGroup i {d,p,r} := by
      rintro ⟨l,hl,hl',hmt⟩
      have he := X.other_unique h I hmt hl hm hn
      exact (mem_sdiff.mp hme).2 ((in_team X).mpr (he ▸ hl'))
    exact (hg (by simp only [defer,ite_eq_right hs]; exact hu)).elim
  apply False.elim
  refine hx ⟨j,ho,hj,hn,?_,p,r,partner J h.feasible⟩
  intro hm' hh
  have hs := disp_scarce X h hi ((in_team X).mp hm') (partner J h.feasible) hh
  exact (ha i _ hq _ hs _ _ _ J.flip (insert_comm _ _ _)).1 hh

end Draft14
end
end Tuza.ColorPlan.RegularIndex

