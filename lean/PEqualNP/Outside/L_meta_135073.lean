import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135073_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135073_aux

theorem PEqualNP.Outside.L_meta_135073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374345643130343175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135073_aux.witness (by decide +kernel)
