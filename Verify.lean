import Tuza
import Lean.Util.CollectAxioms

/-! Inspect all declarations in every project module, including private ones.
Fail on any dependency outside Lean's usual three foundational axioms. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless (`Tuza).isPrefixOf m.module do continue
    modules := modules + 1
    for c in data.constants do
      decls := decls + 1
      if c.isTheorem then proofs := proofs + 1
      if let .axiomInfo _ := c then throwError "Project axiom {c.name}"
      for ax in (← collectAxioms c.name) do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {c.name}"
        used := used.insert ax
  if proofs == 0 then throwError "No project theorems found"
  logInfo m!"Inspected {modules} modules and {decls} declarations including {proofs} theorem declarations (including generated declarations)."
  logInfo m!"Axioms used: {used.toList}"

/-! Follow references in the kernel terms of the endpoints. Traverse the
types and values of project declarations, including private auxiliaries.
Check that the combined argument uses the manuscript constructions. -/
set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless (`Tuza).isPrefixOf m.module do continue
    for c in data.constants do project := project.insert c.name
  let mut queue : List Name := [`Tuza.combined_abstract_bound, `Tuza.graph_bound_with_saving, `Tuza.triangle_packing_covering, `Tuza.Manuscript.all_graphs]
  let mut seen : NameSet := {}
  while let n :: rest := queue do
    queue := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | throwError "Missing declaration {n}"
    let mut refs := c.type.getUsedConstants
    if let some v := c.value? true then refs := refs ++ v.getUsedConstants
    for r in refs do
      if project.contains r && !seen.contains r then queue := r :: queue
  for n in [`Tuza.Manuscript.rows, `Tuza.Manuscript.Rows.combine,
      `Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.build,
      `Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.realize,
      `Tuza.ColorPlan.RegularIndex.Direct22.Groups.paymentP,
      `Tuza.Credits.regular_duality, `Tuza.Signs.sign_test, `Tuza.Credits.MatrixLP.duality, `Tuza.DirectGradient.gradient] do
    unless seen.contains n do throwError "Expected a reference to {n}"
  for n in [`Tuza.Manuscript.RemainingPrice, `Tuza.Manuscript.Remaining, `Tuza.Manuscript.by_lists, `Tuza.Gradient.gradient_strong] do
    if seen.contains n then throwError "Earlier reduction in the proof of the endpoints {n}"
  logInfo m!"Checked proof references from the graph statements across {seen.size} project declarations."

-- Graph statements and parameters
#check Tuza.triangle_packing_covering
#print axioms Tuza.triangle_packing_covering
#check Tuza.combined_abstract_bound
#print axioms Tuza.combined_abstract_bound
#check Tuza.abstract_bound
#print axioms Tuza.abstract_bound
#check Tuza.graph_bound_with_saving
#print axioms Tuza.graph_bound_with_saving
#check Tuza.tuza49
#print axioms Tuza.tuza49
#check Tuza.Manuscript.theorem1_1
#print axioms Tuza.Manuscript.theorem1_1
#check Tuza.Manuscript.all_graphs
#print axioms Tuza.Manuscript.all_graphs
#print Tuza.triangles
#print Tuza.IsPacking
#print Tuza.IsCover
#print Tuza.nu
#print Tuza.tau
#print Tuza.coveringNumber
#print Tuza.packingNumber
#print Tuza.IsOptimal
#print Tuza.Components.deficit
#print Tuza.kappa
#print Tuza.supportRadius
#check Tuza.coveringNumber_le_iff
#print axioms Tuza.coveringNumber_le_iff
#check Tuza.mem_triangles
#print axioms Tuza.mem_triangles
#check Tuza.exists_packing
#print axioms Tuza.exists_packing

-- Sections 2 to 11
#check Tuza.ColorPlan.external_triangle_of_max_score
#print axioms Tuza.ColorPlan.external_triangle_of_max_score
#check Tuza.ColorPlan.structured
#print axioms Tuza.ColorPlan.structured
#check Tuza.ColorPlan.assign
#print axioms Tuza.ColorPlan.assign
#check Tuza.ColorPlan.two_book
#print axioms Tuza.ColorPlan.two_book
#check Tuza.ColorPlan.base_spoke_class
#print axioms Tuza.ColorPlan.base_spoke_class
#check Tuza.ColorPlan.base_rigid
#print axioms Tuza.ColorPlan.base_rigid
#check Tuza.ColorPlan.strong_exclusion
#print axioms Tuza.ColorPlan.strong_exclusion
#check Tuza.ColorPlan.fan_exclusion
#print axioms Tuza.ColorPlan.fan_exclusion
#check Tuza.ColorPlan.OmissionRule.inactive
#print axioms Tuza.ColorPlan.OmissionRule.inactive
#check Tuza.ColorPlan.opposite_classes
#print axioms Tuza.ColorPlan.opposite_classes
#check Tuza.ColorPlan.opposite_spoke
#print axioms Tuza.ColorPlan.opposite_spoke
#check Tuza.ColorPlan.opposite_basic_tip
#print axioms Tuza.ColorPlan.opposite_basic_tip
#check Tuza.ColorPlan.independent
#print axioms Tuza.ColorPlan.independent
#check Tuza.ColorPlan.dominate_full
#print axioms Tuza.ColorPlan.dominate_full
#check Tuza.ColorPlan.dominate_page
#print axioms Tuza.ColorPlan.dominate_page
#check Tuza.ColorPlan.guard
#print axioms Tuza.ColorPlan.guard
#check Tuza.ColorPlan.bookclass
#print axioms Tuza.ColorPlan.bookclass
#check Tuza.ColorPlan.SpecialBooks.special
#print axioms Tuza.ColorPlan.SpecialBooks.special
#check Tuza.ColorPlan.SpecialBooks.full_extra
#print axioms Tuza.ColorPlan.SpecialBooks.full_extra
#check Tuza.ColorPlan.BookRows.type_zero
#print axioms Tuza.ColorPlan.BookRows.type_zero
#check Tuza.ColorPlan.BookRows.type_one
#print axioms Tuza.ColorPlan.BookRows.type_one
#check Tuza.ColorPlan.BookRows.type_two
#print axioms Tuza.ColorPlan.BookRows.type_two
#check Tuza.ColorPlan.Giant.single_partner
#print axioms Tuza.ColorPlan.Giant.single_partner
#check Tuza.ColorPlan.PriorityJoin.merged_mixed
#print axioms Tuza.ColorPlan.PriorityJoin.merged_mixed
#check Tuza.ColorPlan.PriorityJoin.merged_issued_bc
#print axioms Tuza.ColorPlan.PriorityJoin.merged_issued_bc
#check Tuza.ColorPlan.PriorityJoin.merged_issued_giant
#print axioms Tuza.ColorPlan.PriorityJoin.merged_issued_giant
#check Tuza.ColorPlan.ShortSpoke.basic_page
#print axioms Tuza.ColorPlan.ShortSpoke.basic_page
#check Tuza.ColorPlan.ShortSpoke.fan_obligation
#print axioms Tuza.ColorPlan.ShortSpoke.fan_obligation
#check Tuza.ColorPlan.SpokeFan.long_single
#print axioms Tuza.ColorPlan.SpokeFan.long_single
#check Tuza.ColorPlan.SpokeFan.no_common
#print axioms Tuza.ColorPlan.SpokeFan.no_common
#check Tuza.ColorPlan.FanJoin.no_priority
#print axioms Tuza.ColorPlan.FanJoin.no_priority
#check Tuza.ColorPlan.fan_guard
#print axioms Tuza.ColorPlan.fan_guard
#check Tuza.NormalBlocks.preliminary
#print axioms Tuza.NormalBlocks.preliminary
#check Tuza.IsOptimal.cover_spokes
#print axioms Tuza.IsOptimal.cover_spokes
#check Tuza.IsOptimal.residual_six
#print axioms Tuza.IsOptimal.residual_six

-- Sections 12 to 17
#check Tuza.Credits.MatrixLP.weak_duality
#print axioms Tuza.Credits.MatrixLP.weak_duality
#check Tuza.Credits.MatrixLP.duality
#print axioms Tuza.Credits.MatrixLP.duality
#check Tuza.Credits.regular_duality
#print axioms Tuza.Credits.regular_duality
#check Tuza.ColorPlan.RegularIndex.overlap_regular
#print axioms Tuza.ColorPlan.RegularIndex.overlap_regular
#check Tuza.ColorPlan.CommonContact.base_opposite
#print axioms Tuza.ColorPlan.CommonContact.base_opposite
#check Tuza.ColorPlan.paired_full
#print axioms Tuza.ColorPlan.paired_full
#check Tuza.ColorPlan.FanJoin.book_red
#print axioms Tuza.ColorPlan.FanJoin.book_red
#check Tuza.ColorPlan.SpokeFan.two_regular
#print axioms Tuza.ColorPlan.SpokeFan.two_regular
#check Tuza.ColorPlan.ShortSpoke.six_cap
#print axioms Tuza.ColorPlan.ShortSpoke.six_cap
#check Tuza.ColorPlan.ShortSpoke.four_cap
#print axioms Tuza.ColorPlan.ShortSpoke.four_cap
#check Tuza.ColorPlan.CommonContact.overlap_guard
#print axioms Tuza.ColorPlan.CommonContact.overlap_guard
#check Tuza.ColorPlan.GuardCertificate.no_disjoint
#print axioms Tuza.ColorPlan.GuardCertificate.no_disjoint
#check Tuza.ColorPlan.GuardCertificate.outer_tip
#print axioms Tuza.ColorPlan.GuardCertificate.outer_tip
#check Tuza.ColorPlan.GuardCertificate.unique
#print axioms Tuza.ColorPlan.GuardCertificate.unique
#check Tuza.ColorPlan.CommonContact.guard_pair
#print axioms Tuza.ColorPlan.CommonContact.guard_pair
#check Tuza.ColorPlan.PriorityJoin.unshared_long
#print axioms Tuza.ColorPlan.PriorityJoin.unshared_long
#check Tuza.ColorPlan.Giant.unshared_regular
#print axioms Tuza.ColorPlan.Giant.unshared_regular
#check Tuza.ColorPlan.RegularIndex.count_enabled
#print axioms Tuza.ColorPlan.RegularIndex.count_enabled
#check Tuza.ColorPlan.MultipleHigh.book_red
#print axioms Tuza.ColorPlan.MultipleHigh.book_red
#check Tuza.ColorPlan.MultipleHigh.indispensable
#print axioms Tuza.ColorPlan.MultipleHigh.indispensable
#check Tuza.ColorPlan.MultipleHigh.no_L
#print axioms Tuza.ColorPlan.MultipleHigh.no_L
#check Tuza.ColorPlan.ThirdGrowth.shared_R
#print axioms Tuza.ColorPlan.ThirdGrowth.shared_R
#check Tuza.ColorPlan.ThirdGrowth.retained_grant
#print axioms Tuza.ColorPlan.ThirdGrowth.retained_grant

-- The joint construction and both rows
#check Tuza.ColorPlan.RegularIndex.MultipleRow.priority_joint16
#print axioms Tuza.ColorPlan.RegularIndex.MultipleRow.priority_joint16
#check Tuza.ColorPlan.RegularIndex.Direct22.Groups.SharedRow.available_shared
#print axioms Tuza.ColorPlan.RegularIndex.Direct22.Groups.SharedRow.available_shared
#check Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.make
#print axioms Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.make
#check Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.design
#print axioms Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.design
#check Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.budget
#print axioms Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.budget
#check Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.secure
#print axioms Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.secure
#check Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.realize
#print axioms Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.realize
#check Tuza.ColorPlan.RegularIndex.Direct22.paired_bill
#print axioms Tuza.ColorPlan.RegularIndex.Direct22.paired_bill
#check Tuza.ColorPlan.RegularIndex.Direct22.Groups.paymentP
#print axioms Tuza.ColorPlan.RegularIndex.Direct22.Groups.paymentP
#check Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.build
#print axioms Tuza.ColorPlan.RegularIndex.Direct22.Groups.Registry.build
#check Tuza.ColorPlan.RegularIndex.Balanced.summation22
#print axioms Tuza.ColorPlan.RegularIndex.Balanced.summation22
#check Tuza.ColorPlan.RegularIndex.Balanced.overlap_target22
#print axioms Tuza.ColorPlan.RegularIndex.Balanced.overlap_target22
#print Tuza.Manuscript.Rows
#check Tuza.Manuscript.rows
#print axioms Tuza.Manuscript.rows
#check Tuza.Manuscript.Rows.combine
#print axioms Tuza.Manuscript.Rows.combine

-- Section 23
#print Tuza.PaidCover
#print Tuza.Cut.IntegerBill
#print Tuza.PaidHeads
#print Tuza.LocalBills23
#check Tuza.Manuscript.normalized
#print axioms Tuza.Manuscript.normalized
#check Tuza.Manuscript.lemma23_1
#print axioms Tuza.Manuscript.lemma23_1
#check Tuza.Signs.sign_test
#print axioms Tuza.Signs.sign_test
#check Tuza.Manuscript.theorem23_3
#print axioms Tuza.Manuscript.theorem23_3
#check Tuza.Manuscript.components
#print axioms Tuza.Manuscript.components
#check Tuza.DirectGradient.gradient
#print axioms Tuza.DirectGradient.gradient
#check Tuza.DirectGradient.gradient_of_occurrences
#print axioms Tuza.DirectGradient.gradient_of_occurrences
#check Tuza.Manuscript.corollary23_5
#print axioms Tuza.Manuscript.corollary23_5
#check Tuza.Manuscript.maximum_degree
#print axioms Tuza.Manuscript.maximum_degree
#check Tuza.draft23_constants
#print axioms Tuza.draft23_constants
#check Tuza.Manuscript.constants
#print axioms Tuza.Manuscript.constants
#check Tuza.draft23_display
#print axioms Tuza.draft23_display
