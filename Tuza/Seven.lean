import Tuza.LocalCosts

/-!
# The local seven-edge bound

If no local cover uses seven edges, all active pages are hard and every
residual triangle has two necessary edges. In a triangle with hard pages,
each necessary edge determines a nonnecessary edge. Only one necessary
edge can determine a given target, since the shared vertex is the target's tip.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {L K : GroupFamily (Sym2 V)} {P : PageGroup (Sym2 V)}
  {x y a b c d r s w : V} {t v : Finset (Sym2 V)} {e f : Sym2 V}

/-- Orient a selected spoke of a residual triangle from its base endpoint
to the tip of its page. -/
theorem IsOptimal.orient_spoke (h : IsOptimal (triangles G) L)
    (ht : t ∈ residual (triangles G) L K) (he : e ∈ t)
    (hg : P ∈ L) (hv : v ∈ P) (hev : e ∈ v) :
    ∃ a b x y r, P = {tri a b x,tri a b y} ∧ v = tri a b x ∧
      t = tri a x r ∧ e = s(a,x) := by
  have htp : P ∈ touched L t :=
    mem_filter.mpr ⟨hg, not_disjoint_iff.mpr ⟨e,he,subset_support hv hev⟩⟩
  have hgc := (mem_filter.mp ((h.avoidable_structure (triangles_triple G) (mem_residual.mp ht).1
    (mem_residual.mp ht).2.1).2.1 htp)).2
  obtain ⟨a,b,x,y,hp,hv'⟩ : ∃ a b x y, P = {tri a b x,tri a b y} ∧ v = tri a b x := by
    obtain ⟨a,b,x,y,hp,_,_⟩ := (h.feasible.valid _ hg).shape hgc
    rw [hp, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨a,b,x,y,hp,rfl⟩
    · exact ⟨a,b,y,x,hp.trans (pair_comm _ _),rfl⟩
  subst v
  have hne : e ≠ s(a,b) := by
    rintro rfl
    refine disjoint_left.mp (mem_residual.mp ht).2.1.disjoint_core he ?_
    exact mem_biUnion.mpr ⟨P,hg,by rw [hp,fixed_pair]; simp [tri]⟩
  obtain ⟨l,m,n,_,_,_,rfl⟩ := (mem_triangles G).mp (mem_residual.mp ht).1
  rw [tri_edges,mem_insert,mem_insert,mem_singleton] at hev
  rcases hev with h | rfl | rfl
  · contradiction
  · obtain ⟨r, hr⟩ := page_form he
    exact ⟨b,a,x,y,r,by rw [hp,tri_swap b a x,tri_swap b a y],tri_swap _ _ _,hr,rfl⟩
  · obtain ⟨r, hr⟩ := page_form he
    exact ⟨a,b,x,y,r,hp,rfl,hr,rfl⟩

theorem IsOptimal.hard_forces_target (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hp : {tri a b x,tri a b y} ∈ L)
    (ht : tri a x r ∈ residual (triangles G) L K)
    (hn : Necessary (residual (triangles G) L K) L (tri a x r) s(a,x))
    (hh : HardPage (residual (triangles G) L K) (tri a b x)) :
    ¬Necessary (residual (triangles G) L K) L (tri a x r) s(a,r) ∧
      ∃ s, {tri r s a,tri r s b} ∈ L := by
  have hnc := (h.feasible.spoke_not_core hp (h.tip_ne hp ht)).2
  obtain ⟨u,hu,he⟩ := hh.double h.feasible (triangles_triple G) hp
    (mem_insert_self _ _) s(b,x) (mem_sdiff.mpr ⟨by simp [tri],hnc⟩)
  obtain ⟨l,m,n,_,_,_,rfl⟩ := (mem_triangles G).mp (mem_residual.mp hu).1
  obtain ⟨w, hw⟩ := page_form he
  rw [hw] at hu
  exact h.necessary_double hs hp ht hn hu

theorem IsOptimal.not_necessary_of_hard (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (ht : t ∈ residual (triangles G) L K)
    (hg : P ∈ touched L t) (hv : v ∈ P) (hhit : ¬Disjoint t v)
    (hh : HardPage (residual (triangles G) L K) v) :
    ∃ e ∈ t, ¬Necessary (residual (triangles G) L K) L t e := by
  obtain ⟨e,he,hev⟩ := not_disjoint_iff.mp hhit
  have hgf := (mem_filter.mp hg).1
  obtain ⟨a,b,x,y,r,rfl,rfl,rfl,rfl⟩ := h.orient_spoke ht he hgf hv hev
  by_cases hn : Necessary (residual (triangles G) L K) L (tri a x r) s(a,x)
  · exact ⟨_,tip_edge a x r,(h.hard_forces_target hs hgf ht hn hh).1⟩
  · exact ⟨_,he,hn⟩

theorem IsOptimal.hard_opposite_of_hard (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hn : NoLocal (residual (triangles G) L K) K 7)
    (ht : t ∈ residual (triangles G) L K)
    (hg : P ∈ touched L t) (hv : v ∈ P)
    (ho : HardOpposite (residual (triangles G) L K) t P) :
    HardPage (residual (triangles G) L K) v := by
  by_cases hd : Disjoint t v
  · exact ho v hv hd
  obtain ⟨u, hu, hgu, huv, w, hw, huw, hhard⟩ :=
    h.swap_hard (triangles_triple G) ht hg hv hd ho
  obtain ⟨e,he,hne⟩ := h.not_necessary_of_hard hs hu hgu hw huw hhard
  exact h.all_hard_of_not_necessary (triangles_triple G) hs hn hu he hne P hgu v hv huv

theorem IsOptimal.hard_everywhere (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hn : NoLocal (residual (triangles G) L K) K 7)
    (ht : t ∈ residual (triangles G) L K) (hg : P ∈ touched L t) (hv : v ∈ P) :
    HardPage (residual (triangles G) L K) v := by
  obtain ⟨i,hi⟩ := h.some_hard (triangles_triple G) hs (hn.mono (by decide)) ht
  obtain ⟨hit,ho⟩ := mem_hardBooks.mp hi
  obtain ⟨a,ha,hai⟩ := not_disjoint_iff.mp (mem_filter.mp hit).2
  obtain ⟨w,hw,haw⟩ := mem_biUnion.mp hai
  have hh := h.hard_opposite_of_hard hs hn ht hit hw ho
  obtain ⟨e,he,hne⟩ := h.not_necessary_of_hard hs ht hit hw
    (not_disjoint_iff.mpr ⟨a,ha,haw⟩) hh
  have hall := h.all_hard_of_not_necessary (triangles_triple G) hs hn ht he hne
  exact h.hard_opposite_of_hard hs hn ht hg hv (hall P hg)

/-- An endpoint is determined as the tip by avoiding the base. -/
def TipAt (L : GroupFamily (Sym2 V)) (e : Sym2 V) (x : V) : Prop :=
  x ∈ e ∧ ∃ P ∈ L, e ∈ support P ∧ ∀ z ∈ e, (∀ f ∈ fixedEdges P, z ∉ f) ↔ z = x

theorem TipAt.unique (h : IsFeasible (triangles G) L) (hx : TipAt L e x) (hy : TipAt L e y) :
    x = y := by
  obtain ⟨hxe,P,hp,he,hfx⟩ := hx
  obtain ⟨_,Q,hq,he',hfy⟩ := hy
  obtain rfl := h.owner hp hq he he'
  exact (hfy _ hxe).mp ((hfx _ hxe).mpr rfl)

theorem IsFeasible.tipAt (h : IsFeasible (triangles G) L)
    (hp : {tri r s a,tri r s b} ∈ L) (hab : a ≠ b) : TipAt L s(a,r) a := by
  have hv := h.valid _ hp
  obtain ⟨_,hsa,har⟩ := tri_distinct (hv.subset (by simp : tri r s a ∈ _))
  have hne : tri r s a ≠ tri r s b := by
    intro heq
    have hmem : s(s,a) ∈ tri r s b := by rw [← heq]; simp [tri]
    have := endpoint_of_tri hmem (by simp : a ∈ s(s,a))
    grind only
  have hcard := hv.fixed_card (triangles_triple G)
  rw [card_pair hne,ite_eq_left rfl] at hcard
  have hf : fixedEdges {tri r s a,tri r s b} = {s(r,s)} := by
    have hs : s(r,s) ∈ fixedEdges {tri r s a,tri r s b} := by rw [fixed_pair]; simp [tri]
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hs)
      (by rw [card_singleton];omega)).symm
  refine ⟨by simp, _, hp, ?_, ?_⟩
  · rw [Sym2.eq_swap]
    simp [tri_edges]
  · intro z hz
    rw [hf]
    simp only [mem_singleton,forall_eq,Sym2.mem_iff] at hz ⊢
    grind only

theorem IsOptimal.target (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hn : NoLocal (residual (triangles G) L K) K 7)
    (ht : t ∈ residual (triangles G) L K) (he : e ∈ t)
    (hne : Necessary (residual (triangles G) L K) L t e) :
    ∃ d ∈ t, ¬Necessary (residual (triangles G) L K) L t d ∧ ∃ z ∈ e, TipAt L d z := by
  obtain ⟨i, hi, hei⟩ := mem_biUnion.mp ((mem_residual.mp ht).2.2 he)
  obtain ⟨w, hw, hew⟩ := mem_biUnion.mp hei
  have hgi := hs hi
  have hhit : i ∈ touched L t :=
    mem_filter.mpr ⟨hgi,not_disjoint_iff.mpr ⟨e,he,subset_support hw hew⟩⟩
  have hh := h.hard_everywhere hs hn ht hhit hw
  obtain ⟨a,b,x,y,r,rfl,rfl,rfl,rfl⟩ := h.orient_spoke ht he hgi hw hew
  obtain ⟨hnr,s,hq⟩ := h.hard_forces_target hs hgi ht hne hh
  have hab := (tri_distinct ((h.feasible.valid _ hgi).subset (by simp : tri a b x ∈ _))).1
  exact ⟨_, tip_edge a x r, hnr, a, by simp, h.feasible.tipAt hq hab⟩

theorem no_triangle_star (ht : t ∈ triangles G) (x : V) (hh : ∀ e ∈ t, x ∈ e) : False := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := (mem_triangles G).mp ht
  have h1 := Sym2.mem_iff.mp (hh s(a,b) (by simp [tri]))
  have h2 := Sym2.mem_iff.mp (hh s(b,c) (by simp [tri]))
  have h3 := Sym2.mem_iff.mp (hh s(c,a) (by simp [tri]))
  have := ha.ne
  have := hb.ne
  have := hc.ne
  grind only

/-- Every nonempty residual subfamily on a designated set of books has
a local cover using at most seven edges. -/
theorem IsOptimal.local_seven (h : IsOptimal (triangles G) L) (hs : K ⊆ L)
    (hne : (residual (triangles G) L K).Nonempty) :
    ∃ t ∈ residual (triangles G) L K, LocalCoverAt (residual (triangles G) L K) K t 7 := by
  by_contra! hn
  obtain ⟨t,ht⟩ := hne
  obtain ⟨e,he,f,hf,hef,hen,hfn⟩ := h.two_necessary (triangles_triple G) hs hn ht
  obtain ⟨d,hd,hdn,x,hxe,hxd⟩ := h.target hs hn ht he hen
  obtain ⟨c,hc,hcn,y,hyf,hyc⟩ := h.target hs hn ht hf hfn
  have hed : e ≠ d := fun h => hdn (h ▸ hen)
  have hfd : f ≠ d := fun h => hdn (h ▸ hfn)
  have hte : t = {e,f,d} := by
    have hsub : ({e,f,d} : Finset _) ⊆ t :=
      insert_subset he (insert_subset hf (singleton_subset_iff.mpr hd))
    exact (eq_of_subset_of_card_le hsub (by
      rw [triangles_triple G _ (mem_residual.mp ht).1]
      simp [card_insert_of_notMem,hef,hed,hfd])).symm
  have hcd : c = d := by
    rw [hte,mem_insert,mem_insert,mem_singleton] at hc
    exact (hc.resolve_left fun h => hcn (h ▸ hen)).resolve_left fun h => hcn (h ▸ hfn)
  subst c
  obtain rfl := hxd.unique h.feasible hyc
  apply no_triangle_star (mem_residual.mp ht).1 x
  intro i hi
  rw [hte,mem_insert,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact hxe
  · exact hyf
  · exact hxd.1

/-- Iterate the local covers. A packing containing just the selected central
triangles can still avoid one full page of every original group. -/
theorem IsOptimal.pack_seven (h : IsOptimal (triangles G) L) (hs : K ⊆ L) :
    ∃ P C, IsPacking (triangles G) P ∧ Avoidable L (P.biUnion id) ∧
      P.biUnion id ⊆ occupied K ∧ IsCover (residual (triangles G) L K) C ∧
      C.card ≤ 7 * P.card := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
  by_cases hne : (residual (triangles G) L K).Nonempty
  · obtain ⟨t, ht, C, hc, hloc⟩ := h.local_seven hs hne
    let A := touched K t
    have hA : A ⊆ K := filter_subset _ _
    obtain ⟨htH,hat,hto⟩ := mem_residual.mp ht
    have hto' : t ⊆ occupied A := subset_occupied_touched hto
    obtain ⟨e,he⟩ := (triangles_triple G).ne htH
    obtain ⟨g, hg, _⟩ := mem_biUnion.mp (hto' he)
    obtain ⟨P,D,hp,hav,hocc,hcov,hsize⟩ :=
      ih (K \ A) (sdiff_ssubset hA ⟨g,hg⟩) (Subset.trans sdiff_subset hs)
    have hd := (((h.feasible.mono hs).disjoint_parts hA).mono hto' hocc :
      Disjoint t (P.biUnion id))
    have hn : t ∉ P := fun hm => disjoint_left.mp hd he (mem_biUnion.mpr ⟨t,hm,he⟩)
    refine ⟨insert t P, C ∪ D, hp.insert htH ((disjoint_biUnion_right _ _ _).mp hd),
      ?_, ?_, ?_, ?_⟩
    · rw [biUnion_insert]
      intro i hi
      by_cases hit : Disjoint t (support i)
      · obtain ⟨v,hv,hvu⟩ := hav i hi
        exact ⟨v,hv,disjoint_union_left.mpr ⟨hit.mono_right (subset_support hv),hvu⟩⟩
      · have hiA : i ∈ A := by
          have him : i ∈ touched L t := mem_filter.mpr ⟨hi, hit⟩
          rw [h.feasible.touched_eq hs hto] at him
          exact him
        obtain ⟨v,hv,hvt⟩ := hat i hi
        have hvA : v ⊆ occupied A := Subset.trans (subset_support hv) (support_subset_occupied hiA)
        exact ⟨v,hv,disjoint_union_left.mpr ⟨hvt,
          ((h.feasible.mono hs).disjoint_parts hA).symm.mono hocc hvA⟩⟩
    · rw [biUnion_insert]
      exact union_subset hto (Subset.trans hocc (occupied_mono sdiff_subset))
    · intro u hu
      by_cases hshare : Disjoint (touched K u) A
      · obtain ⟨hm,ha,ho⟩ := mem_residual.mp hu
        have hsub : touched K u ⊆ K \ A := fun _ hi =>
          mem_sdiff.mpr ⟨(mem_filter.mp hi).1,disjoint_left.mp hshare hi⟩
        obtain ⟨a,ha,had⟩ := hcov u (mem_residual.mpr
          ⟨hm,ha,Subset.trans (subset_occupied_touched ho) (occupied_mono hsub)⟩)
        exact ⟨a,ha,mem_union_right _ had⟩
      · obtain ⟨a,ha,hac⟩ := hloc _ hu hshare
        exact ⟨a,ha,mem_union_left _ hac⟩
    · rw [card_insert_of_notMem hn]
      exact (card_union_le _ _).trans (by omega)
  · refine ⟨∅,∅,empty_packing _,?_,by simp,?_,by simp⟩
    · intro g hg
      obtain ⟨v,hv⟩ := (h.feasible.valid _ hg).nonempty
      exact ⟨v,hv,by simp⟩
    · exact fun u hu => False.elim (hne ⟨u,hu⟩)

theorem IsOptimal.tau_residual_seven (h : IsOptimal (triangles G) L) (hs : K ⊆ L) :
    tau (residual (triangles G) L K) ≤ 7 * (packingNumber G - L.card) := by
  obtain ⟨P,C,hp,hav,_,hcov,hsize⟩ := h.pack_seven hs
  exact hcov.tau_le.trans (hsize.trans
    (Nat.mul_le_mul_left _ (h.feasible.deficit_bound (triangles_triple G) hp hav)))

theorem IsOptimal.deterministic_seven (h : IsOptimal (triangles G) L) :
    coveringNumber G + 2 * (books L).card ≤ 3 * L.card + (supplement G L).card +
      7 * (packingNumber G - L.card) := by
  have hh := h.feasible.deterministic_residual (K := books L)
    (fun _ ht hd => (mem_residual.mp (h.missed_mem_residual ht hd)).2.2)
  exact hh.trans (Nat.add_le_add_left
    (h.tau_residual_seven (show books L ⊆ L from filter_subset _ _)) _)

end Tuza
