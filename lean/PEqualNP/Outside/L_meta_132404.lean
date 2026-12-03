import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132404_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [13, 1]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132404_aux

theorem PEqualNP.Outside.L_meta_132404 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373276909975555533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132404_aux.witness (by decide +kernel)
