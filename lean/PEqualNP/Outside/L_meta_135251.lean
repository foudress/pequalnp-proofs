import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135251_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [16, 12]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135251_aux

theorem PEqualNP.Outside.L_meta_135251 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3892859327933512362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135251_aux.witness (by decide +kernel)
