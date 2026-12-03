import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132357_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132357_aux

theorem PEqualNP.Outside.L_meta_132357 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373794762500129023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132357_aux.witness (by decide +kernel)
