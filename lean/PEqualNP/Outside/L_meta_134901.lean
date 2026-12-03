import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134901_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134901_aux

theorem PEqualNP.Outside.L_meta_134901 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107058674155167744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134901_aux.witness (by decide +kernel)
