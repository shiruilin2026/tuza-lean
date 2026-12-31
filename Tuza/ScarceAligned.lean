import Tuza.ScarceSides
import Tuza.ReserveSaving

/-! # Reduction outside type X

When both short demands carry options, their red is common and
neither has an additional contact. A side carrying several options
forces the last list to be empty, as does one option opposite a long
basic list and no option on the remaining side.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


structure Aligned (C : ColorPlan G F) (S : Finset (Sym2 V))
    (f g m : Sym2 V) : Prop extends C.Scarce S f g m where
  same : ∀ {k l}, C.BaseKey g k → C.BaseKey m l → k = l

theorem Scarce.alternatives (A : C.Scarce S f g m) :
    (∃ k l, C.SplitBases S f g m k l) ∨ C.Aligned S f g m := by
  by_cases hx : ∃ k l, C.SplitBases S f g m k l
  · exact .inl hx
  exact .inr ⟨A,fun h₁ h₂ => by_contra fun hn => hx ⟨_,_,A,h₁,h₂,hn⟩⟩

theorem Scarce.of_sizes (hs : {S} ∈ F) (hf : f ∈ S) (hg : g ∈ S) (hm : m ∈ S)
    (hfg : f ≠ g) (hfm : f ≠ m) (hgm : g ≠ m) (hg' : C.basicTriangles g = ∅)
    (hm' : C.basicTriangles m = ∅) (hv : IsFeasible (triangles G) F) : C.Scarce S f g m := by
  have hc := triangles_triple G _ ((hv.valid _ hs).subset (mem_singleton_self _))
  have he : ({f,g,m} : Finset _) = S := eq_of_subset_of_card_le
    (insert_subset hf (insert_subset hg (singleton_subset_iff.mpr hm)))
    (by simp [card_insert_of_notMem,hfg,hfm,hgm,hc])
  exact ⟨hs,hf,hg,hm,hfg,hfm,hgm,NoBasicOff.of_empty he.symm hg' hm'⟩

theorem Scarce.few_options (A : C.Scarce S f g m) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs) (B : C.BaseKey g k) : (C.exteriorOptions f).card ≤ 2 := by
  by_contra! hn
  have h₁ : Three (C.BaseKey f) := by
    obtain ⟨a,b,c,ha,hb,hc,h₁,h₂,h₃⟩ := two_lt_card_iff.mp hn
    exact ⟨a,b,c,(mem_exteriorOptions.mp ha).2,(mem_exteriorOptions.mp hb).2,
      (mem_exteriorOptions.mp hc).2,h₁,h₂,h₃⟩
  exact C.three_base_exclusion h hi A.single A.first A.second A.fg h₁ ⟨k,B⟩

theorem outer_classes (C : ColorPlan G F) (g : Sym2 V) :
    C.exteriorOptions g ⊆ C.baseKeys g := fun _ h =>
  C.mem_baseKeys.mpr (mem_exteriorOptions.mp h).2

theorem blue_contact_outer (hb : a ∈ C.blue) (hr : r ∉ extended G F)
    (ht : {g,a,r} ∈ triangles G) : C.BasicKey g r ∨ C.ExteriorOption g r := by
  by_cases hn : a ∈ bases (F \ C.B)
  · obtain ⟨i,hi,hf⟩ := mem_biUnion.mp hn
    have hs := C.released_base hi hb hf
    obtain ⟨d,hd,_⟩ := C.input _ hs
    exact .inr ⟨hr,a,d,r,⟨_,hs,hf,hd⟩,.inl ⟨hr,rfl⟩,.inl hr,ht⟩
  exact .inl ⟨hr,a,mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1,hn⟩,ht⟩

namespace Aligned
variable (A : C.Aligned S f g m)
include A

theorem swap : C.Aligned S f m g :=
  ⟨A.toScarce.swap,fun h₁ h₂ => (A.same h₂ h₁).symm⟩

theorem one (C₁ : C.ExteriorOption g k) (C₂ : C.ExteriorOption m k) :
    C.exteriorOptions g = {k} := by
  ext t
  rw [mem_exteriorOptions,mem_singleton]
  exact ⟨fun ht => A.same ht.2 C₂.2,fun he => he.symm ▸ C₁⟩

include h

theorem full_one (B : C.BasicKey f p) (C₁ : C.ExteriorOption g k) (C₂ : C.ExteriorOption m k) :
    C.fullTriangles g = C.exteriorBases g := by
  have hk : p ≠ k := by
    rintro rfl
    exact C.exterior_pair h A.single A.first A.second A.last A.fg A.fm A.gm B.any
      (.inr C₁.2) (.inr C₂.2) B.1
  exact full_of_outer h.feasible (A.toScarce.no_plain h B C₂ hk)
    fun _ hq => (A.same hq C₂.2).symm ▸ C₂.1

omit h in
theorem no_base (H : C.ExteriorOption g k) (hn : C.exteriorOptions m = ∅)
    (J : C.BaseKey m l) : False := by
  obtain rfl := A.same H.2 J
  exact notMem_empty _ (hn ▸ mem_exteriorOptions.mpr (show C.ExteriorOption m k from ⟨H.1,J⟩))

theorem empty_last (H : C.ExteriorOption g k) (hn : C.exteriorOptions m = ∅)
    (hl : Two (C.BasicKey f) ∨ Two (C.ExteriorOption g) ∧ ∃ p, C.BasicKey f p) :
    C.fullTriangles m = ∅ := by
  have hx : ∀ q, ¬ C.PlainKey m q := by
    rcases hl with hh|⟨hh,p,hp⟩
    · obtain ⟨p,hp,hpk⟩ := hh.avoid k
      exact A.toScarce.swap.no_plain h hp H hpk
    obtain ⟨q,hq,hqp⟩ := hh.avoid p
    exact A.toScarce.swap.no_plain h hp hq hqp.symm
  rw [full_of_no_plain h.feasible hx]
  apply eq_empty_of_forall_notMem
  intro T hT
  obtain ⟨k,hk⟩ := base_triangles_nonempty ⟨T,hT⟩
  exact A.no_base H hn hk

include hi

theorem indispensable (I : C.Incidence S T f p) : ¬ C.Dispensable S T := by
  intro hd
  obtain ⟨_,_,X,_⟩ := A.toScarce.certificate h hi I hd
  exact X.diff (A.same X.left X.right)

end Aligned

include h hi in
theorem same_option_no_base (A : C.Scarce S f g m) (H : C.ExteriorOption g k)
    (J : C.ExteriorOption m k) (P : C.BaseKey f p) : False := by
  have hn : p ≠ k := by
    rintro rfl
    exact C.exterior_pair h A.single A.first A.second A.last A.fg A.fm A.gm
      (.inr P) (.inr H.2) (.inr J.2) H.1
  obtain ⟨a,d,r,ha,hr,h₁,ht⟩ := P
  obtain ⟨b,e,hb,hu⟩ := H.triangle
  obtain ⟨q,l,hq,hv⟩ := J.triangle
  have A₁ : C.Tag k k := .inl ⟨H.1,rfl⟩
  have H₁ := C.two_base_contacts h hi A.single A.first A.second A.fg ht hu rfl rfl
    ha hb h₁ (.inl H.1) hr A₁ hn
  have H₂ := C.two_base_contacts h hi A.single A.first A.last A.fm ht hv rfl rfl
    ha hq h₁ (.inl H.1) hr A₁ hn
  obtain rfl := H₁.unique h.feasible H₂
  obtain rfl := hb.same_input hq h.feasible hi
  exact A.gm (common_partner_unique h A.single A.second A.last hu hv A₁ A₁).1

include h hi in
theorem Scarce.total_four (A : C.Scarce S f g m)
    (H : (C.exteriorOptions g).Nonempty) (J : (C.exteriorOptions m).Nonempty) :
    C.exteriorOptions f = ∅ ∧ (C.exteriorOptions g).card + (C.exteriorOptions m).card ≤ 4 := by
  rcases A.alternatives with ⟨_,_,X⟩|X
  · exact ⟨X.no_options h hi,Nat.le_trans (Nat.le_add_right _ _) (X.four h hi)⟩
  obtain ⟨k,hk⟩ := H
  obtain ⟨l,hl⟩ := J
  have H := mem_exteriorOptions.mp hk
  have J := mem_exteriorOptions.mp hl
  obtain rfl := X.same H.2 J.2
  rw [X.one H J,X.swap.one J H]
  exact ⟨eq_empty_of_forall_notMem fun _ hp =>
    same_option_no_base h hi A H J (mem_exteriorOptions.mp hp).2,by simp⟩

end
end Tuza.ColorPlan

