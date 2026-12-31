import Tuza.ScarcePath

/-! # Two pairs of spokes at the two-option class

A repeated coordinate in each direction forces the path obstruction.
Two spokes on one prescribed page move the free endpoint along a
support edge, since the unchanged spoke cannot also lie on that page.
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

variable {x y z w : V}

include h in
theorem same_opp_page (A : C.Calls a d) (hu : u ∈ C.oppArea d) (hv : v ∈ C.oppArea d) :
    ∃ i ∈ books (F \ C.B), ∃ P ∈ i, u ∈ P ∧ v ∈ P := by
  obtain ⟨i,hi,hdi,hn⟩ := A.opp_spoke h.feasible hu
  have ho := h.feasible.mono (show F \ C.B ⊆ F from sdiff_subset)
  have hi' := (mem_filter.mp hi).1
  obtain ⟨P,hP,hq⟩ := ho.avoid_noncore hn _ hi'
  have hh {u} (hu : u ∈ C.oppArea d) : u ∈ P := by
    obtain ⟨_,_,j,hj,hdj,_,hall⟩ := mem_oppArea.mp hu
    obtain rfl := ho.owner hi' hj hdi hdj
    exact (hall P hP).resolve_left (disjoint_singleton_left.mp hq)
  exact ⟨_,hi,_,hP,hh hu,hh hv⟩

def GridEntry (C : ColorPlan G F) (S T : Finset (Sym2 V)) (f u v : Sym2 V) :=
  ∃ q ∈ T, {q,u,v} ∈ triangles G ∧
    ∃ p r, C.CommonContact S T f p r ∧ r ∉ extended G F ∧ q ≠ p

theorem GridEntry.swap (H : C.GridEntry S T f u v) : C.GridEntry S T f v u := by
  obtain ⟨q,hq,ht,hh⟩ := H
  exact ⟨q,hq,by rw [pair_comm]; exact ht,hh⟩

include h in
theorem change_endpoint (A : C.Calls a d) (hu : s(x,z) ∈ C.oppArea d) (hu' : u ∈ C.oppArea d)
    (ht : {T} ∈ F) (hq : s(x,y) ∈ T) (hh : {s(x,y),s(x,z),s(y,z)} ∈ triangles G)
    (H : C.GridEntry S U f u s(y,z)) (hne : T ≠ U) : C.Shift S f T x y := by
  obtain ⟨i,hi,P,hP,h₁,h₂⟩ := same_opp_page h A hu hu'
  have hI := (mem_sdiff.mp (mem_filter.mp hi).1).1
  have htri := (h.feasible.valid _ hI).subset hP
  have hs {e} (he : e ∈ P) : e ∈ occupied (books (F \ C.B)) :=
    mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨P,hP,he⟩⟩
  have hxy : x ≠ y := (show G.Adj x y from triangle_subset_edges G hh (by simp : s(x,y) ∈ _)).ne
  have hy : y ∉ u := fun h₃ => book_not_single h.feasible ht
    (hs (triangle_ends htri h₁ h₂ (by simp : x ∈ _) h₃ hxy)) hq
  obtain ⟨q,hq',ht',p,r,W,hr,_⟩ := H
  obtain ⟨α,β,γ,rfl,rfl,he,_⟩ := named_contact ht' rfl
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have ha : x ≠ α := by
      rintro rfl
      exact hne (singleton_injective (h.feasible.owner ht W.second
        (by simpa using hq : s(x,y) ∈ _) (by simpa using hq')))
    exact ⟨U,hne,α,hq',hs (triangle_ends htri h₁ h₂ (by simp) (by simp) ha),p,r,W,hr⟩
  exact False.elim (hy (by simp))

include h in
theorem grid_no_corner (A : C.Calls a d) (B : C.Calls b e)
    (hu : u ∈ C.oppArea d) (hv : v ∈ C.oppArea e)
    (hu' : k ∈ C.oppArea d) (hv' : l ∈ C.oppArea e)
    (H : C.GridEntry S T f u v) (J : C.GridEntry S W f k v)
    (L : C.GridEntry S U f u l) (hn : T ≠ W) (hn' : T ≠ U) : False := by
  obtain ⟨q,hq,ht,p,r,D,hr,hp⟩ := H
  obtain ⟨x,y,z,rfl,rfl,rfl,_⟩ := named_contact ht rfl
  have X := change_endpoint h A hu hu' D.second hq ht J hn
  have Y := change_endpoint h B hv hv' D.second (x := y) (y := x)
    (by rw [eq_swap]; exact hq) (by rw [eq_swap,pair_comm]; exact ht) L.swap hn'
  exact Shift.no_path h D hr hq hp X Y

include h in
theorem GridEntry.unique (A : C.GridEntry S T f u v) (B : C.GridEntry S U f u v) : T = U := by
  obtain ⟨q,hq,ht,_,_,H,_⟩ := A
  obtain ⟨q',hq',ht',_,_,J,_⟩ := B
  rw [insert_comm] at ht ht'
  obtain rfl := partner_of_same_red ht ht'
  exact singleton_injective (h.feasible.owner H.second J.second
    (by simpa using hq : q ∈ _) (by simpa using hq'))

include h in
theorem grid_size {ι : Type*} (N : Finset ι) (Y : ι ↪ Finset (Sym2 V))
    (A : C.Calls a d) (B : C.Calls b e)
    (H : ∀ n ∈ N, ∃ u ∈ C.oppArea d, ∃ v ∈ C.oppArea e, C.GridEntry S (Y n) f u v) :
    N.card ≤ 2 := by
  let : Nonempty (Sym2 V) := ⟨f⟩
  choose! u hu v hv W using H
  have hh (n) (hn : n ∈ N) (m) (hm : m ∈ N) (t) (ht : t ∈ N)
      (hne : n ≠ m) (hnt : n ≠ t) (h₁ : u n = u m) (h₂ : v n = v t) : False := by
    exact grid_no_corner h A B (hu _ hn) (hv _ hn) (hu _ ht) (hv _ hm)
      (W _ hn) (h₂.symm ▸ W _ ht) (h₁.symm ▸ W _ hm)
      (fun he => hnt (Y.injective he)) (fun he => hne (Y.injective he))
  by_contra! h₃
  obtain ⟨n,m,t,hn,hm,ht,h₁,h₂,h₃⟩ := two_lt_card_iff.mp h₃
  have repeat_three {D : Finset (Sym2 V)} (hc : D.card ≤ 2)
      {a b c} (ha : a ∈ D) (hb : b ∈ D) (hc' : c ∈ D) : a = b ∨ a = c ∨ b = c := by
    by_contra! hn
    exact not_lt.mpr hc (two_lt_card_iff.mpr ⟨a,b,c,ha,hb,hc',hn⟩)
  have hr := repeat_three (A.opp_count h.feasible) (hu _ hn) (hu _ hm) (hu _ ht)
  have hs := repeat_three (B.opp_count h.feasible) (hv _ hn) (hv _ hm) (hv _ ht)
  have ha (n) (hn : n ∈ N) (m) (hm : m ∈ N) (hne : n ≠ m)
      (h₁ : u n = u m) (h₂ : v n = v m) : False :=
    hne (Y.injective ((W n hn).unique h (by rw [h₁,h₂]; exact W m hm)))
  grind only

include h hi in
theorem RegularIndex.B_neighbors (I : C.RegularIndex) (P : I.Plans)
    (A : C.OptionSide S f g) : (I.unshared P S f g).card ≤ 2 := by
  obtain ⟨k,l,hk,hl,hne⟩ := A.two
  obtain ⟨a,d,U⟩ := hk.side A.edge A.other
  obtain ⟨b,e,H⟩ := hl.side A.edge A.other
  exact grid_size h _ ⟨I.single,I.single_inj⟩ U.call H.call
    (I.B_pairs h hi P U H hk.1 hl.1 hne)


end
end Tuza.ColorPlan

