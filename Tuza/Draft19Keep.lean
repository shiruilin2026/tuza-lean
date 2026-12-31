import Tuza.Draft19Exception

/-! ## The second basic contact at a sole-request C

Use only the light site's own heads rule. A prior request is allowed,
but at this destination the only incoming red is the one on A. The
other contact E cannot be a base use or a D′ pair, and it cannot lead
to a regular order. Consequently its purchase survives the base changes. -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {B : Batch C J} {h : IsOptimal (triangles G) F}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    {T S : Edges V} {p q r : Sym2 V}

namespace Setup
variable (R : B.Setup h P) (X : C.RegularIndex) (K : C.BlockKit)
    (hi : C.DistinctInputs) (Y : C.ScarceTable)
    (Q : C.scarceSites → Finset (Sym2 V)) (U : C.MarkBuy)
    {j : J} {Z : C.Short19Request}

/-- Only local heads service by the light users is needed. An earlier
order to a priority site must be listed in the actual inbox. -/
def lightHeads : Prop :=
  ∀ (i : E) (l : (P i).contacts), ((P i).request l).role = .light →
    ∀ (a : C.scarceSites) p r, Y.rate a = .C4 →
      C.PriorityJoin a.val i.val p ((P i).request l).demand r →
      ¬ C.Dispensable i.val {p,((P i).request l).demand,r} →
      ∀ σ c, ¬ K.secured true σ c {p,((P i).request l).demand,r} →
        R.handled hi U true σ c {p,((P i).request l).demand,r} ∨
        (∃ u, X.entry u = i.val ∧ X.ToRegular u {p,((P i).request l).demand,r}) ∨
        r ∈ Q a

theorem light_of_duties (hf : E ⊆ X.further.image X.entry) (O : X.Orders)
    (hd : RegularIndex.Draft22.Duties X K R.assembly h hi O U) :
    R.lightHeads X K hi Y Q U := by
  intro i l hl a p r hr H hn σ c hu
  obtain ⟨u,hm,he⟩ := mem_image.mp (hf i.property)
  have I := partner H h.feasible
  rw (occs := .pos [1]) [←he] at I hn
  rcases hd true σ c u hm _ _ _ I hn hu with hs|hn|hp|⟨ht,_⟩
  · exact .inl (.inl hs)
  · exact .inl (.inr (.inl hn))
  · exact .inl (.inr (.inr hp))
  exact .inr (.inl ⟨u,he,ht⟩)

variable {R X K hi Y Q U}
theorem light_safe (ho : ∀ j, B.single j ∉ E)
    (hh : R.lightHeads X K hi Y Q U)
    {i : E} {l : (P i).contacts} (hl : ((P i).request l).role = .light)
    {a : C.scarceSites} (hr : Y.rate a = .C4) (hu : r ∉ Q a)
    (H : C.PriorityJoin a.val i.val p ((P i).request l).demand r)
    (σ : C.B → Fin 3) (c : V → Bool)
    (hn : ¬ K.secured true σ c {p,((P i).request l).demand,r}) :
    R.A.safe (R.A.guard18 h hi) U true σ c {p,((P i).request l).demand,r} := by
  have hnd := (RegularIndex.large_partner19 h hi Y hr H).1
  rcases hh i l hl a p r hr H hnd σ c hn with (hs|⟨u,he,_⟩|⟨v,he⟩)|⟨u,he,ht⟩|hq
  · exact hs
  · exact (RestrictedPair.not_light h H _ he.symm).elim
  · have he' := he.trans (R.request_eq v)
    exact (B.not_paired_join h (fun j he => ho j (he.symm ▸ i.property)) H
      (he'.symm ▸ v.property)).elim
  · have I := partner H h.feasible
    rw (occs := .pos [1]) [←he] at I
    obtain ⟨v,hv,he'⟩ := mem_image.mp (X.scarce_sub a.property)
    exact (X.no_partner_regular h I (X.further_outside hv)
      (fun heq => (H.common h.feasible).ne (he'.symm.trans ((congrArg X.entry heq).trans he)))
      (not_disjoint_iff.mpr ⟨_,by simp,he'.symm ▸ H.first⟩) ht).elim
  exact (hu hq).elim

/-- U can be the local purchases before the base changes or their
retained part afterwards. No payment by the recipient for A is used. -/
theorem keep_second (ho : ∀ j, B.single j ∉ E)
    (hh : R.lightHeads X K hi Y Q U) (D : R.Exception j Z)
    (hr : Y.rate Z.dest = .C4) (hq : ∀ r ∈ Q Z.dest, r = Z.red)
    {W : C.MarkBuy}
    (hs : ∀ σ c T, R.A.safe (R.A.guard18 h hi) U true σ c T → ¬ Disjoint T (W true σ c)) :
    D.pair.Needs W := by
  apply D.pair.via_second h (K := K)
  intro T ht hu r H hn σ c he
  have hd : T = D.site.val := singleton_injective (h.feasible.owner ht (P D.site).single
    (show ((P D.site).request D.slot).demand ∈ support {T} by simpa using hu)
    (by simpa using (P D.site).demand D.slot))
  subst T
  exact hs σ c _ (light_safe ho hh D.light hr (fun hm => hn (hq r hm)) H σ c he)

theorem already_kept (ho : ∀ j, B.single j ∉ E)
    (hh : R.lightHeads X K hi Y Q U) (D : R.Exception j Z)
    (hr : Y.rate Z.dest = .C4) (hq : ∀ r ∈ Q Z.dest, r = Z.red) :
    D.pair.Needs U := by
  apply keep_second ho hh D hr hq
  intro σ c T hs
  change R.A.stable _ _ _ _ at hs
  obtain ⟨e,he,hU,_⟩ := hs
  exact not_disjoint_iff.mpr ⟨e,he,hU⟩

end Setup
end
end Tuza.ColorPlan.Draft19.Batch
