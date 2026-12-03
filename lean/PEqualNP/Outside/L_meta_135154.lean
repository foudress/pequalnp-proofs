import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135154_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.and, [13, 13]⟩,
    ⟨.and, [14, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135154_aux

theorem PEqualNP.Outside.L_meta_135154 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083810232565528320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135154_aux.witness (by decide +kernel)
