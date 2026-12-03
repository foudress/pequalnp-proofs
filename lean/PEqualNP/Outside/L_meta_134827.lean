import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134827_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134827_aux

theorem PEqualNP.Outside.L_meta_134827 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392700053533409365 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134827_aux.witness (by decide +kernel)
