import Tuza.Direct16BothAt

/-! ## §22. Transfers across one contact having two late endpoints -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
variable {L : Groups X}

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}

namespace Registry

namespace Both16
variable (R : Registry L) (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (P : X.Plans) (v₀ : JointDraw V → Supply F)
    (long : Fin (singleCount F) → Edges V → Prop)
    (z : Ends X T) {x : L.other → Move V} {N : Tuza.Requests.Neighbor} {m : Mode}

include h hi z

theorem send (hl : z.i ∈ late X)
    (H : L.Sends (X.entry z.i) T m) : ∃ x N, Match R z x N := by
  by_cases hu : uses R z.j T
  · obtain ⟨a,he,ha⟩ := hu
    have J := z.flip.join
    change C.PriorityJoin (X.entry z.j) (X.entry z.i) z.g z.f z.r at J
    rw [←he] at J
    obtain ⟨y,N,hy,hn,hE,hc,hg⟩ := match19 h hi (L.siteLate a) hl J z.flip.eq ha m
    let x : L.other → Move V := fun b => if b = a then y else blank
    refine ⟨x,N,?_,?_,?_,guard_source h H hn hE⟩
    · intro b
      by_cases hb : b = a
      · subst b
        simpa [x] using hy
      simpa [x,hb] using ((R.row b).port T).blank_legal h hi
    · rw [L.grant_eq _ h H,sum_eq_single a]
      · simpa [x] using hc
      · intro b _ hb
        simp [x,hb,blank]
      simp
    intro w s b h₁ h₂
    have hs := sender_test R h H h₁
    rcases receiver_test R h H (z.ne h) h₂ with ⟨hp,_⟩|⟨a',he',_,rfl,hA⟩
    · exact (active_head R a ha he hp).elim
    obtain rfl := L.siteInj (he'.trans he.symm)
    have hh := (hg w s).resolve_right hs
    exact (hA (by simpa [x] using hh)).elim
  refine ⟨fun _ => blank,.ordinary,fun a => ((R.row a).port T).blank_legal h hi,
    ?_,?_,guard_source h H (by decide) ?_⟩
  · rw [L.grant_eq _ h H]
    cases m <;> norm_num [blank,Mode.rule,Tuza.Requests.remaining,routine,restricted]
  · intro w s b h₁ h₂
    have hs := sender_test R h H h₁
    rcases receiver_test R h H (z.ne h) h₂ with ⟨_,rfl⟩|⟨a,he,ha,_⟩
    · exact (hs (by cases m <;> rfl)).elim
    exact (hu ⟨a,he,ha⟩).elim
  intro Z _ _ hE
  simp [needsE] at hE


omit h hi z in
theorem silence (hs : ¬L.sent T) (hu : openAt R T x N w s b i) :
    (i ∈ R.paired ∧ b = false) ∨
    ∃ a, L.siteNo a = i ∧ ((R.row a).port T).active ∧ b = true ∧ ¬(x a).gate w s := by
  rcases hu with hP|hA|⟨_,H,_⟩
  · exact .inl hP
  · exact .inr hA
  exact (hs ⟨_,_,H⟩).elim

omit h hi z in
theorem two_heads (hs : ¬L.sent T) (h₁ : openAt R T x N w s b i)
    (h₂ : openAt R T x N w s b i') :
    (i ∈ R.paired ∧ i' ∈ R.paired) ∨
    ∃ a c : L.other, L.siteNo a = i ∧ L.siteNo c = i' ∧ ((R.row a).port T).active ∧
      ((R.row c).port T).active ∧ ¬(x a).gate w s ∧ ¬(x c).gate w s := by
  rcases silence R hs h₁ with ⟨hp,rfl⟩|⟨a,ha,hu,rfl,hg⟩
  · rcases silence R hs h₂ with ⟨hp',_⟩|⟨_,_,_,he,_⟩
    · exact .inl ⟨hp,hp'⟩
    cases he
  rcases silence R hs h₂ with ⟨_,he⟩|⟨c,hc,hv,_,hg'⟩
  · cases he
  exact .inr ⟨a,c,ha,hc,hu,hv,hg,hg'⟩

theorem quiet (hs : ¬L.sent T) (hu : ¬uses R z.i T ∨ ¬uses R z.j T) :
    Match R z (fun _ => blank) .ordinary := by
  refine ⟨fun a => ((R.row a).port T).blank_legal h hi,?_,?_,fun _ H => (hs ⟨_,_,H⟩).elim⟩
  · simp [blank,grant,hs]
  intro w s b h₁ h₂
  refine (two_heads R hs h₁ h₂).resolve_right ?_
  rintro ⟨a,c,hA,hC,ha,hc,_⟩
  exact hu.elim (fun h => h ⟨a,hA,ha⟩) (fun h => h ⟨c,hC,hc⟩)

theorem dual (hs : ¬L.sent T) (hu : uses R z.i T) (hv : uses R z.j T) :
    ∃ x N, Match R z x N := by
  obtain ⟨a,hA,ha⟩ := hu
  obtain ⟨c,hC,hc⟩ := hv
  have hne : a ≠ c := fun he => z.ne h (hA.symm.trans ((congrArg L.siteNo he).trans hC))
  have J := z.join
  rw [←hA,←hC] at J
  obtain ⟨p,q,hp,hq,hm,hg⟩ := deal h hi (L.siteLate a) (L.siteLate c) J z.eq ha hc
  let x : L.other → Move V := fun b => if b = a then p else if b = c then q else blank
  have xa : x a = p := by simp [x]
  have xc : x c = q := by simp [x,hne.symm]
  refine ⟨x,.ordinary,?_,?_,?_,fun _ H => (hs ⟨_,_,H⟩).elim⟩
  · intro b
    by_cases hb : b = a
    · subst b; rwa [xa]
    by_cases he : b = c
    · subst b; rwa [xc]
    simpa [x,hb,he] using ((R.row b).port T).blank_legal h hi
  · have hsum (b : L.other) :
        (x b).fee = (if b = a then p.fee else 0) + (if b = c then q.fee else 0) := by
      by_cases hb : b = a
      · subst b; simp [xa,hne]
      by_cases he : b = c
      · subst b; simp [xc,hne.symm]
      simp [x,hb,he,blank]
    simp_rw [hsum]
    simpa [sum_add_distrib,grant,hs] using hm
  intro w s b h₁ h₂
  refine (two_heads R hs h₁ h₂).resolve_right ?_
  rintro ⟨a',c',hA',hC',_,_,h₁',h₂'⟩
  have hea := L.siteInj (hA'.trans hA.symm)
  have hec := L.siteInj (hC'.trans hC.symm)
  rw [hea,xa] at h₁'
  rw [hec,xc] at h₂'
  exact (hg w s).elim h₁' h₂'

theorem pick (hl : z.i ∈ late X) (hl' : z.j ∈ late X) : ∃ x N, Match R z x N := by
  by_cases hs : L.sent T
  · obtain ⟨m,H|H⟩ := sender h z hs
    · exact send R h hi z hl H
    obtain ⟨x,N,M⟩ := send R h hi z.flip hl' H
    exact ⟨x,N,M.reverse R z.flip⟩
  by_cases hu : uses R z.i T
  · by_cases hv : uses R z.j T
    · exact dual R h hi z hs hu hv
    exact ⟨_,_,quiet R h hi z hs (.inr hv)⟩
  exact ⟨_,_,quiet R h hi z hs (.inl hu)⟩

end Both16

theorem both_at (R : Registry L) (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (P : X.Plans) (v₀ : JointDraw V → Supply F)
    (long : Fin (singleCount F) → Edges V → Prop)
    (z : Ends X T) (hl : z.i ∈ late X) (hl' : z.j ∈ late X) :
    ∃ x N Q, ∀ W₀ : Wire X, R.AtContact h P W₀ v₀ long T x N Q := by
  obtain ⟨x,N,M⟩ := Both16.pick R h hi z hl hl'
  exact ⟨x,N,X.noRequests,Both16.produce R h hi P v₀ long z hl hl' M⟩

end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22

