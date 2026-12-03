import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135172_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 9]⟩], 17⟩

end PEqualNP.Outside.L_meta_135172_aux

theorem PEqualNP.Outside.L_meta_135172 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446473843212880440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135172_aux.witness (by decide +kernel)
