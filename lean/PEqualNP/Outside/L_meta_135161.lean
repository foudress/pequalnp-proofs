import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135161_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 14]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [16, 10]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135161_aux

theorem PEqualNP.Outside.L_meta_135161 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081164150510387438 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135161_aux.witness (by decide +kernel)
