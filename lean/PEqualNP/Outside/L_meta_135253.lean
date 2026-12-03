import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135253_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135253_aux

theorem PEqualNP.Outside.L_meta_135253 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11854881667339452467 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135253_aux.witness (by decide +kernel)
