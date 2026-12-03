import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135545_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135545_aux

theorem PEqualNP.Outside.L_meta_135545 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6651918149842173920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135545_aux.witness (by decide +kernel)
