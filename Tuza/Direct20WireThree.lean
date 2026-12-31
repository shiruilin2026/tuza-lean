import Tuza.Direct20WireAdjust

/-! ## §17. Different tip with J on the short demand -/
namespace Tuza.ColorPlan.RegularIndex.Draft14
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (K : C.BlockKit)
    {i : Fin (singleCount F)} {S T : Edges V}
    {e f g k r p d t b l : Sym2 V}


variable {a q s : Sym2 V}
open BlockKit.OfferedPart

private theorem lights17 {R W : Edges V} (h : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) (hR : C.LightEligible S R) (hW : C.LightEligible S W) :
    ∃ P : C.TicketSite S, P.DuoRoles ∧ P.fee ≤ 27/2 ∧
      ∀ σ c T, (T = R ∨ T = W) → ¬K.secured true σ c T → P.Due T true c := by
  have hh : ∀ T ∈ ({R,W} : Finset _), C.LightEligible S T := by
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl) <;> assumption
  obtain ⟨P,_,hP,hq,hd⟩ := TicketSite.light_receipt h hs hh
  refine ⟨P,hP,?_,fun σ c T hT => hd K σ c T (by simpa only [mem_insert,mem_singleton] using hT)⟩
  rw [hq]
  have hn : (({R,W} : Finset _).card : ℚ) ≤ 2 := by exact_mod_cast (card_le_two : ({R,W} : Finset _).card ≤ 2)
  linarith only [hn]



include h in
private theorem third_tickets (A : C.ThirdGrowth S e f g r) (H : C.SideBase S e g p d t)
    (ho : t ∉ extended G F) (J : C.SideBase S e f b l s)
    (hS : C.OnlySingles S f) :
    ∃ R : C.TicketSite S, R.DuoRoles ∧ R.fee ≤ (if s ∈ extended G F then 27/4 else 27/2) ∧
      ∀ σ c T, (T = {g,p,t} ∨ T = {f,b,s}) → ¬K.secured true σ c T → R.Due T true c := by
  by_cases hs : s ∈ extended G F
  · have hh : ∀ T ∈ ({({g,p,t} : Edges V)} : Finset _), C.LightEligible S T := by
      intro T ht
      obtain rfl := mem_singleton.mp ht
      exact A.third_light H ho
    obtain ⟨R,_,hR,hq,hd⟩ := TicketSite.light_receipt h.feasible A.single hh
    refine ⟨R,hR,by rw [hq,card_singleton,Nat.cast_one,ite_eq_left hs]; norm_num,?_⟩
    rintro σ c T (rfl|rfl) hcard
    · exact hd K σ c _ (mem_singleton_self _) hcard
    obtain ⟨k,hk⟩ := C.tag_of_red J.red
    have hke : k ∈ extended G F := by_contra fun hn => hn ((C.exterior_tag hk hn) ▸ hs)
    exact False.elim (hcard (history h (J.at_single h.feasible A.single hk) hke))
  have hJ : C.LightEligible S {f,b,s} :=
    ⟨f,A.second,mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
      ⟨J.triangle,_,_,_,J.call,J.red,rfl⟩,s,by simp,hs⟩,hS.free h.feasible A.single A.second⟩
  rw [ite_eq_right hs]
  exact lights17 K h.feasible A.single (A.third_light H ho) hJ

include h hi in
theorem different_short_funded (A : C.ThirdGrowth S e f g r) (H : C.SideBase S e g p d t)
    (ho : t ∉ extended G F) (hn : t ≠ r) (J : C.SideBase S e f b l s) :
    ∃ L : DraftRow K S, L.Funded ∧ (∑ T ∈ L.requests, (L.offerAt T).price) ≤
      (if s ∈ extended G F then 36 else 61/2) := by
  obtain ⟨a,B⟩ := A.basic.primary
  obtain ⟨hD,hZ,_⟩ := A.two_long h H ho hn
  obtain ⟨q,Z⟩ := hZ.primary
  obtain ⟨w,D⟩ := hD.primary
  have hp := A.different_partners h H ho hn (.inr rfl) B.triangle B.partner
  let o : Offer := if s ∈ extended G F then .relaxed else .standard
  have hprice : 9 ≤ o.price := by unfold o; split <;> decide +kernel
  have hB : C.DraftDuty S {f,a,r} o :=
    ⟨⟨⟨f,A.second,B.basic,.inl hprice⟩,hp⟩,
      f,A.second,a,r,B,rfl,.option A.last A.gm.symm (H.exterior ho) hn⟩
  have hD' : C.DraftDuty S {e,w,r} o :=
    ⟨⟨⟨e,A.first,D.basic,.inl hprice⟩,
      A.different_partners h H ho hn (.inl rfl) D.triangle D.partner⟩,
      e,A.first,w,r,D,rfl,.option A.last A.fm.symm (H.exterior ho) hn⟩
  have hZ' : C.DraftDuty S {e,q,t} o := by
    refine ⟨⟨⟨e,A.first,Z.basic,.inl hprice⟩,A.long_partner h H ho J Z.triangle Z.partner⟩,
      e,A.first,q,t,Z,rfl,?_⟩
    by_cases hs : s ∈ extended G F
    · exact .inl (ite_eq_left hs)
    exact .option A.second A.fg.symm (J.exterior hs)
      (A.short_distinct h H ho J (.inl ⟨hs,rfl⟩ : C.Tag s s)).2
  have hS : C.OnlySingles S f := fun T hT => (A.short_basic B hT).symm ▸ hp
  obtain ⟨R,hR,hq,hd⟩ := third_tickets h K A H ho J hS
  obtain ⟨P,hP,hl,hc⟩ := different_tails22 h hi K A H ho hn
  let U : Finset (Edges V) := {{f,a,r},{e,w,r},{e,q,t}}
  have hcard : U.card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
  have hall : ∀ T ∈ U, C.DraftDuty S T o := by
    simp only [U,mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl) <;> assumption
  have hs : (∑ T ∈ U, (C.recipientOffer S T o).price) ≤
      (if s ∈ extended G F then 36 else 61/2) := by
    by_cases hm : s ∈ extended G F
    · have hn' : (U.card : ℚ) ≤ 3 := by exact_mod_cast hcard
      simp only [o,ite_eq_left hm,recipientOffer,reduceCtorEq,false_and,↓reduceIte,sum_const,nsmul_eq_mul]
      rw [show Offer.relaxed.price = 12 by decide +kernel]
      linarith
    have hd' := A.skip_long h H ho hn J D (D.partner_incidence h A.single A.first hD'.duty.partner)
    unfold o
    rw [ite_eq_right hm,ite_eq_right hm]
    exact (DraftRow.one_required h hi (n := 2) hcard (by simp [U]) hd').trans (by norm_num)
  refine DraftRow.realize hcard hall ⟨R,P,hR,fun σ => (hl σ).mono (by decide),?_,?_⟩ hs
  · split_ifs at hq ⊢ <;> linarith only [hP,hq]
  unfold U
  rintro (_|_) σ c T x k I _ hu hm
  · exact (hc _ σ c T hu hm ⟨rfl,_,_,I⟩).elim
  have hT := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · have hlim := A.one_extra h hi H ho hn
    rw [A.one_short h hi H ho J,card_singleton] at hlim
    have hh := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp
      (show (C.fullTriangles x \ C.basicTriangles x).card = 0 by omega))
    exact .inr ⟨rfl,by simp only [mem_insert,mem_singleton]; exact .inr (A.long_basic h H ho hn D Z (hh hT))⟩
  · by_cases hU : T ∈ C.basicTriangles x
    · exact .inr ⟨rfl,mem_insert.mpr (.inl (A.short_basic B hU))⟩
    have hh := mem_sdiff.mpr ⟨hT,hU⟩
    rw [A.one_short h hi H ho J,mem_singleton] at hh
    exact .inl (hd σ c T (.inr hh) hu)
  rw [A.singleton h H,mem_singleton] at hT
  exact .inl (hd σ c T (.inl hT) hu)


end
end Tuza.ColorPlan.RegularIndex.Draft14
