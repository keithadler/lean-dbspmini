import DBSPmini
import DBSPminiFFI

/-! The build fails if any result starts depending on `sorry` or a new axiom. -/

/-- info: 'DBSPmini.Live.live_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Live.live_correct
/-- info: 'DBSPmini.Live.push_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Live.push_change
/-- info: 'DBSPmini.Op.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Op.join
/-- info: 'DBSPmini.Op.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Op.reduce
/-- info: 'DBSPmini.Op.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Op.distinct
/-- info: 'DBSPmini.Op.weight_distinct_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Op.weight_distinct_spec
/-- info: 'DBSPmini.Op.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Op.reach
/-- info: 'DBSPmini.Op.weight_reachSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Op.weight_reachSpec
/-- info: 'DBSPmini.Graph.reached_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Graph.reached_iff
/-- info: 'DBSPmini.Op.min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Op.min
/-- info: 'DBSPmini.Op.max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Op.max
/-- info: 'DBSPmini.Op.weight_min_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Op.weight_min_spec
/-- info: 'DBSPmini.Op.weight_max_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Op.weight_max_spec
/-- info: 'DBSPmini.FFI.Session.view_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.FFI.Session.view_correct
/-- info: 'DBSPmini.FFI.Plan.query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.FFI.Plan.query
/-- info: 'DBSPmini.Query.withStep' does not depend on any axioms -/
#guard_msgs in #print axioms DBSPmini.Query.withStep
/-- info: 'DBSPmini.Op.joinOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Op.joinOn
/-- info: 'DBSPmini.Op.reduceOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Op.reduceOn
/-- info: 'DBSPmini.Op.labelled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.Op.labelled
/-- info: 'DBSPmini.FFI.Session.reopen_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.FFI.Session.reopen_correct
/-- info: 'DBSPmini.FFI.Session.snapshot_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.FFI.Session.snapshot_correct
/-- info: 'DBSPmini.FFI.Wire.decodeSaved_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DBSPmini.FFI.Wire.decodeSaved_of_decode
