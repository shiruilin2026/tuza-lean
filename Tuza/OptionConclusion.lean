import Tuza.OptionMatching
import Tuza.OptionLengths

/-! # Lemma 9.2(2), both endpoints with options -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}
variable {a' b' d' l' r' s' : Sym2 V}
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u,v) s(u,w) s(v,w))
  (A : C.OptionSide (tri u v x) s(u,v) e) (B : C.OptionSide (tri u w y) s(u,w) k)
  (hn : [u,v,w,x,y].Nodup)

theorem OptionSide.card_two (A : C.OptionSide S f e) (hs : {S} ∈ F)
    (h₃ : ¬ Three (C.ExteriorOption e)) : (C.exteriorBases e).card = 2 := by
  rw [← card_exteriorOptions hs A.edge]
  have h₂ : 1 < (C.exteriorOptions e).card := by
    simpa only [Two,one_lt_card_iff,mem_exteriorOptions] using A.two
  have h₁ : ¬ 2 < (C.exteriorOptions e).card := by
    simpa only [Three,two_lt_card_iff,mem_exteriorOptions] using h₃
  omega

theorem OptionSide.of_count (he : e ∈ S) (hs : {S} ∈ F) (hne : e ≠ f)
    (X : C.NoBasicOff S f) (hc : 2 ≤ (C.exteriorBases e).card) : C.OptionSide S f e := by
  rw [← card_exteriorOptions hs he] at hc
  obtain ⟨r,s,hr,hs,hne'⟩ := one_lt_card_iff.mp hc
  exact ⟨X,he,hne,r,s,mem_exteriorOptions.mp hr,mem_exteriorOptions.mp hs,hne'⟩

theorem OptionSide.at_join (A : C.OptionSide (tri u v x) s(u,v) e)
    (hn : [u,v,w,x,y].Nodup) (he : C.ExteriorOption e s(v,w)) :
    tri v x w ∈ C.exteriorBases e := by
  obtain ⟨a,d,U⟩ := he.side A.edge A.other
  obtain ⟨rfl,rfl⟩ := U.join_red hn
  rw [tri_edges]
  exact mem_exteriorBases.mpr ⟨U.member,_,by simp,he.1⟩

include J h hinj A B hn in
theorem merged_options :
    (C.exteriorBases e).card = 2 ∧ (C.exteriorBases k).card = 2 ∧
    ((e = s(v,x) ∧ k = s(w,y) ∧ tri v x w ∈ C.exteriorBases e ∧
      tri w y v ∈ C.exteriorBases k) ∨
    (e = s(u,x) ∧ k = s(u,y) ∧ C.exteriorOptions e = C.exteriorOptions k ∧
      ∀ r ∈ C.exteriorOptions e, ∃ z, r = s(u,z) ∧ tri u x z ∈ C.exteriorBases e ∧
        tri u y z ∈ C.exteriorBases k)) := by
  obtain ⟨_,_,_,U,hr,hrt⟩ := A.away s(v,w)
  obtain ⟨_,_,_,W,hs,hst⟩ := B.away s(v,w)
  refine ⟨A.card_two J.left (J.no_three_options h hinj A W hs hst),
    B.card_two J.right (J.flip.no_three_options h hinj B U hr hrt),?_⟩
  rcases options_either h hinj J A B hn with ⟨he,hk,hu,hw⟩|⟨rfl,rfl⟩
  · have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
    refine .inl ⟨he,hk,A.at_join hn hu,B.at_join hn' ?_⟩
    rw [Sym2.eq_swap (a := w) (b := v)]
    exact hw
  refine .inr ⟨rfl,rfl,?_,?_⟩
  · ext r
    simpa only [mem_exteriorOptions] using same_options h hinj J A B hn r
  intro r hr
  have H := mem_exteriorOptions.mp hr
  obtain ⟨a,d,U⟩ := H.side A.edge A.other
  obtain ⟨z,l,rfl,rfl,W⟩ := common_pair h hinj J A B hn U H.1
  refine ⟨z,rfl,?_,?_⟩
  · rw [tri_edges]
    exact mem_exteriorBases.mpr ⟨U.member,_,by simp,H.1⟩
  · rw [tri_edges]
    exact mem_exteriorBases.mpr ⟨W.member,_,by simp,H.1⟩

end Tuza.ColorPlan

