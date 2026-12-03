import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135155_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135155_aux

theorem PEqualNP.Outside.L_meta_135155 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867051035788577288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135155_aux.witness (by decide +kernel)
