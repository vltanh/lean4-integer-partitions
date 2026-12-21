module

public meta import Lean.Elab.Command
-- One `import all` line per module of the library and per Solution of `palomar/`, so that the
-- proofs are visible (the module system hides them from a plain `import`). Generate the lines with
--   { find IntegerPartitions -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
-- No Challenge is imported: each holds a copy of definitions of the library.
import all IntegerPartitions.Analysis.Gamma
import all IntegerPartitions.Analysis.MellinBound
import all IntegerPartitions.Analysis.Rectangle
import all IntegerPartitions.Basic
import all IntegerPartitions.Conjugation.Basic
import all IntegerPartitions.Defs
import all IntegerPartitions.Dilogarithm.Basic
import all IntegerPartitions.ErdosLehner.Bonferroni
import all IntegerPartitions.ErdosLehner.Compositions
import all IntegerPartitions.ErdosLehner.FewParts
import all IntegerPartitions.ErdosLehner.LimitLaw
import all IntegerPartitions.ErdosLehner.MergeParts
import all IntegerPartitions.ErdosLehner.Ratio
import all IntegerPartitions.ErdosLehner.Sieve
import all IntegerPartitions.ErdosLehner.SieveSums
import all IntegerPartitions.ErdosLehner.SplitParts
import all IntegerPartitions.EulerRecurrence.Basic
import all IntegerPartitions.HardyRamanujan.Basic
import all IntegerPartitions.HardyRamanujan.Central
import all IntegerPartitions.HardyRamanujan.Circle
import all IntegerPartitions.HardyRamanujan.Concentration
import all IntegerPartitions.HardyRamanujan.GenFun
import all IntegerPartitions.HardyRamanujan.LogGenFun
import all IntegerPartitions.HardyRamanujan.LogVariable
import all IntegerPartitions.HardyRamanujan.MellinExpansion
import all IntegerPartitions.HardyRamanujan.Modular
import all IntegerPartitions.HardyRamanujan.ModularCentral
import all IntegerPartitions.HardyRamanujan.ModularProof
import all IntegerPartitions.HardyRamanujan.Parameters
import all IntegerPartitions.HardyRamanujan.Tails
import all IntegerPartitions.Recurrence.Basic
import all IntegerPartitions.Szekeres.BaseCase
import all IntegerPartitions.Szekeres.Basic
import all IntegerPartitions.Szekeres.Comments
import all IntegerPartitions.Szekeres.Compositions
import all IntegerPartitions.Szekeres.Derivatives
import all IntegerPartitions.Szekeres.Equation
import all IntegerPartitions.Szekeres.Estimates
import all IntegerPartitions.Szekeres.Formula
import all IntegerPartitions.Szekeres.Induction
import all IntegerPartitions.Szekeres.LargeParts
import all IntegerPartitions.Szekeres.Reversion
import all IntegerPartitions.Szekeres.Taylor
import all IntegerPartitions.UpperBound.Basic
import all ErdosLehner.Solution
import all PartitionNumber.Solution
import all PartitionsAtMost.Solution
import all Szekeres.Solution

/-!
# Axiom audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

Checks every declaration of the library and of the Solutions in `palomar/`, including private and
auxiliary ones: the run fails if one depends on an axiom other than Lean's standard `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` shows up as the axiom `sorryAx`, and fails the run
too (`allowSorry := false`); with `allowSorry := true`, for work in progress, the declarations that
depend on `sorryAx` are listed instead. (The Challenges in `palomar/`, whose theorems are stated
with `sorry`, are not imported.) Prints the axioms on which the theorems of the Solutions depend.
-/

open Lean Elab Command

namespace Audit

/-- Whether declarations may still depend on `sorryAx`. -/
meta def allowSorry : Bool := false

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The theorems of the Challenges in `palomar/`, as proved in the Solutions. -/
meta def solutionResults : List Name :=
  [``ErdosLehnerChallenge.erdosLehner_fewParts,
   ``ErdosLehnerChallenge.isEquivalent_partitionNumberAtMost_choose,
   ``ErdosLehnerChallenge.tendsto_partitionNumberAtMost_div_partitionNumber,
   ``ErdosLehnerChallenge.tendsto_partitionNumberAtMost_floor_div_partitionNumber,
   ``PartitionNumberChallenge.partitionNumber_eq_sum_pentagonal,
   ``PartitionNumberChallenge.hasSum_pentagonal_partitionNumber,
   ``PartitionNumberChallenge.not_forall_partitionNumber_eq_sum_pentagonal_pos,
   ``PartitionNumberChallenge.partitionNumber_le_exp,
   ``PartitionNumberChallenge.log_partitionNumber_le,
   ``PartitionNumberChallenge.hasSum_partitionNumber_mul_pow,
   ``PartitionNumberChallenge.isEquivalent_tsum_partitionNumber_mul_exp,
   ``PartitionNumberChallenge.isEquivalent_partitionNumber,
   ``PartitionsAtMostChallenge.partitionNumberAtMost_eq_add,
   ``PartitionsAtMostChallenge.partitionNumberAtMost_zero_left,
   ``PartitionsAtMostChallenge.partitionNumberAtMost_zero_right,
   ``PartitionsAtMostChallenge.partitionNumberAtMost_one_right,
   ``PartitionsAtMostChallenge.partitionNumberAtMost_of_le,
   ``PartitionsAtMostChallenge.partitionNumberAtMost_le_partitionNumber,
   ``PartitionsAtMostChallenge.card_parts_conjugate,
   ``PartitionsAtMostChallenge.conjugate_mem_restricted_le_iff,
   ``PartitionsAtMostChallenge.exists_equiv_conjugate,
   ``PartitionsAtMostChallenge.partitionNumberAtMost_eq_card_restricted,
   ``SzekeresChallenge.hasSum_dilog,
   ``SzekeresChallenge.dilog_one,
   ``SzekeresChallenge.dilog_one_sub_exp_neg,
   ``SzekeresChallenge.dilog_one_sub_exp_add_dilog_one_sub_exp_neg,
   ``SzekeresChallenge.existsUnique_szekeresV,
   ``SzekeresChallenge.szekeresV_pos,
   ``SzekeresChallenge.szekeresV_eq,
   ``SzekeresChallenge.sq_mul_integral_szekeresV,
   ``SzekeresChallenge.szekeresV_eq_mul_sqrt_dilog_one_sub_exp,
   ``SzekeresChallenge.partitionNumberAtMost_szekeres,
   ``SzekeresChallenge.partitionNumberAtMost_szekeres_of_one_le,
   ``SzekeresChallenge.isEquivalent_partitionNumberAtMost_szekeres]

/-- Whether `m` is a module of the library or a Solution of `palomar/`. -/
meta def isLibraryModule (m : Name) : Bool :=
  [`IntegerPartitions, `ErdosLehner, `PartitionNumber, `PartitionsAtMost, `Szekeres].any
    (·.isPrefixOf m)

/-- The constants declared in the library and in the Solutions. -/
meta def libraryConstants (env : Environment) : Array Name := Id.run do
  let mut s : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.push c
  return s

elab "#audit" : command => do
  let env ← getEnv
  let mut rows : Array String := #[]
  for n in solutionResults do
    let axs ← liftCoreM <| collectAxioms n
    rows := rows.push s!"{n}: {axs.toList}"
  logInfo ("\n".intercalate rows.toList)
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  let mut sorries : Array Name := #[]
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    let other := axs.filter (!standardAxioms.contains ·)
    if other.isEmpty then continue
    if other.all (· == ``sorryAx) then
      unless c.isInternal do sorries := sorries.push c
    else
      bad := bad.push c
  let sorted := sorries.qsort (·.toString < ·.toString)
  logInfo (s!"Checked {library.size} declarations of the library and the Solutions.\n" ++
    s!"{sorted.size} public declarations depend on `sorryAx`:\n" ++
    "\n".intercalate (sorted.toList.map toString))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"
  if !allowSorry && !sorries.isEmpty then
    throwError m!"declarations depend on `sorryAx`: {sorted}"

end Audit

#audit
