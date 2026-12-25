import DBSPmini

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
