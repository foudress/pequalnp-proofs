import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134873_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_134873_aux

theorem PEqualNP.Outside.L_meta_134873 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18080825435498936458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134873_aux.witness (by decide +kernel)
