import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135557_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135557_aux

theorem PEqualNP.Outside.L_meta_135557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12307474445921222228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135557_aux.witness (by decide +kernel)
