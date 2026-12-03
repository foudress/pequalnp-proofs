import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135226_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_135226_aux

theorem PEqualNP.Outside.L_meta_135226 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582020694143659936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135226_aux.witness (by decide +kernel)
