import Tuza.ListSizes
import Tuza.ListTriple
import Tuza.ExteriorKeys

/-! # No additions at unused edges or short fan edges (Lemma 4.3)

The hypotheses are lower bounds on class counts. This lets the proof
cover several types without their numerical exceptions or upper bounds.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} (C : ColorPlan G F) {S : Finset (Sym2 V)}
    {e f g a b c l k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)

include h hs he hf hg hef heg hfg in
/-- Two basic classes at e and two full nonbase classes at f suffice.
Thus the second list may use a marked reserve. -/
theorem ordinary_unused (ha : Two (C.BasicKey e)) (hb : Two (C.PlainKey f))
    (hc : C.AnyKey g c) : False := by
  obtain ⟨a,ha',hac⟩ := ha.avoid c
  obtain ⟨b,hb',hbc⟩ := hb.avoid c
  have hab : a = b := by
    by_contra hn
    exact C.no_list_triple h hs he hf hg hef heg hfg ha'.plain hb' hc hn hac hbc
  subst b
  obtain ⟨u,hu,hua⟩ := ha.avoid a
  have huc : u = c := by
    by_contra hn
    exact C.no_list_triple h hs he hf hg hef heg hfg hu.plain hb' hc hua hn hac
  subst u
  obtain ⟨v,hv,hva⟩ := hb.avoid a
  have hvc : v = c := by
    by_contra hn
    exact C.no_list_triple h hs he hf hg hef heg hfg ha'.plain hv hc hva.symm hac hn
  subst v
  exact C.exterior_pair h hs he hf hg hef heg hfg hu.any hv.any hc hu.1

include h hs he hf hg hef heg hfg in
/-- Two marked reserve classes on f and three basic classes on e. -/
theorem reserve_unused (ha : Three (C.BasicKey e)) (hb : Two (C.PlainKey f))
    (hc : C.AnyKey g c) : False := by
  obtain ⟨b,hb,hbc⟩ := hb.avoid c
  obtain ⟨a,ha,hab,hac⟩ := ha.avoid b c
  exact C.no_list_triple h hs he hf hg hef heg hfg ha.plain hb hc hab hac hbc

include h hs he hf hg hef heg hfg in
/-- Any class on the second short edge of a fan is its original
exterior class and can only be basic. -/
theorem fan_short (ha : Three (C.BasicKey e)) (hb : C.BasicKey f b)
    (hb' : C.BasicKey g b) (hc : C.AnyKey g c) : c = b ∧ C.BasicKey g c ∧ ¬ C.BaseKey g c := by
  have heq : c = b := by
    by_contra hcb
    obtain ⟨a,ha,hab,hac⟩ := ha.avoid b c
    exact C.no_list_triple h hs he hf hg hef heg hfg ha.plain hb.plain hc hab hac (Ne.symm hcb)
  subst c
  exact ⟨rfl,hb',C.basic_not_base h hs hg hb'⟩

include h hinj hs he hf hg hef heg hfg in
/-- At a medium single, two base contacts suffice, independently of the
larger thresholds needed later in the paper for the price estimates. -/
theorem medium_unused (ha : Two (C.BasicKey e)) (hb : C.BasicKey f b)
    (hbase : Two (C.BaseKey f)) (hgb : ¬ ∃ k, C.BasicKey g k)
    (hc : C.AnyKey g c) : False := by
  have hext : c ∉ extended G F := by
    by_cases hcb : c = b
    · exact hcb.symm ▸ hb.1
    obtain ⟨a,ha',hab⟩ := ha.avoid b
    have hac : a = c := by
      by_contra hn
      exact C.no_list_triple h hs he hf hg hef heg hfg ha'.plain hb.plain hc hab hn (Ne.symm hcb)
    exact hac ▸ ha'.1
  have hcg : C.BaseKey g c := hc.resolve_left (fun hl =>
    hgb ⟨c,C.exterior_basic h.feasible hl hext⟩)
  have hcf : ¬ C.BaseKey f c := by
    intro hk
    by_cases hcb : c = b
    · subst c
      exact C.basic_not_base h hs hf hb hk
    obtain ⟨a,ha',hab⟩ := ha.avoid b
    have hac : a = c := by
      by_contra hn
      exact C.no_list_triple h hs he hf hg hef heg hfg ha'.plain hb.plain hc hab hn (Ne.symm hcb)
    subst a
    exact C.exterior_pair h hs he hf hg hef heg hfg ha'.any (.inr hk) hc hext
  obtain ⟨l,k,hl,hk,hlk⟩ := hbase
  rcases C.base_pair_limit h hinj hs hg hf hfg.symm hcg hl hk hlk with hcl|hck
  · exact hcf (hcl.symm ▸ hl)
  · exact hcf (hck.symm ▸ hk)

end Tuza.ColorPlan
