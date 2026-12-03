import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135167_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [15, 10]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [8, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135167_aux

theorem PEqualNP.Outside.L_meta_135167 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207142350799387386 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135167_aux.witness (by decide +kernel)
