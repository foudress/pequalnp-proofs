import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134081_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134081_aux

theorem PEqualNP.Outside.L_meta_134081 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3723126328491996160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134081_aux.witness (by decide +kernel)
