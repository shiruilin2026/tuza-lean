import Tuza.UnsharedSaved

/-! # Joint coverage on the exceptional split event -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

open Credits (halfPow bit)
variable {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}
    {R : Finset (Edges V)} (Q : X.Orders)

include h
theorem saved_permit (hf : f ∈ X.entry i)
    (hq : q ∈ C.blue) (hw : ∀ w, X.fixedLong D L Q i f w true ⊆ C.exteriorBases f)
    (hR : R ⊆ X.splitsLong D i f) (hs : C.exteriorBases f ∪ R = {{f,q,r}})
    {w : JointDraw V} {s : Draw (ContactIndex V)} {c : V → Bool} {σ : C.B → Fin 3}
    (I : C.Incidence (X.entry i) T f k)
    (hd : ¬ C.Dispensable (X.entry i) T) (hn : ¬ K.secured true σ c T)
    (ha : Disjoint T (oneShort g a r g b c ∪ X.savedHead D L Q i f g a b q R w s c)) :
    X.longPermit D L Q i f w true s T := by
  by_contra hv
  have hec := (I.unpaid hn).1
  obtain ⟨ht,_,_,_,p,hp',t,hr,_,rfl⟩ := I
  have hfc : Cut.same c p = false :=
    Bool.eq_false_iff.mpr (fun hh => hn ⟨p,by simp,.inl ⟨hp',hh⟩⟩)
  have hrc := Trial.red_same ht hec hfc
  have hm := red_unpaid h.feasible hr hrc (K := K) (b := true) (σ := σ)
    (fun hh => hn ⟨t,by simp,.inr hh⟩)
  have hh : p ∈ X.refusals D L Q i f w true s :=
    mem_filter.mpr ⟨hp',t,hr,hm,ht,hd,hv⟩
  by_cases hpat : X.pattern i (X.splitsLong D i f) R s
  · unfold savedHead at ha
    rw [ite_eq_left hpat] at ha
    have hy : {f,p,t} ∈ X.fixedLong D L Q i f w true ∪
        X.declined i true (X.splitsLong D i f) s := by
      by_cases hu : {f,p,t} ∈ X.splitsLong D i f
      · refine mem_union_right _ (mem_filter.mpr ⟨hu,?_⟩)
        obtain ⟨hB,hR,hN,_⟩ := mem_filter.mp hu
        exact fun hx => hv ⟨hB,fun z e u k H => False.elim (hR ⟨z,e,u,k,H⟩),
          fun _ => by rw [ite_eq_right hN]; exact hx⟩
      exact mem_union_left _ (mem_filter.mpr ⟨C.mem_fullTriangles.mpr ⟨ht,p,hp',t,hr,rfl⟩,
        hu,hd,⟨_,_,hp',hr,hm,rfl⟩,s,hv⟩)
    rw [X.pattern_declined hR hpat] at hy
    have hz : ({f,p,t} : Edges V) = {f,q,r} :=
      mem_singleton.mp (hs ▸ (show {f,p,t} ∈ C.exteriorBases f ∪ R from
        (union_subset_union (hw w) (Subset.refl R)) hy))
    rw [hz] at hn ha
    exact baseWithSlot_hits c True (BlockKit.unpaid_act hn
      (C.single_edge_blue h.feasible (X.entry_single _) hf) hq) ha
  have ht' : longTake f (X.refusals D L Q i f w true s) c := ⟨p,hh,hec,hfc⟩
  exact disjoint_left.mp ha (by simp : f ∈ _) (by simp [savedHead,hpat,keptLong,ht'])

end
end Tuza.ColorPlan.RegularIndex
