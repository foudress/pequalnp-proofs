import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132036_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [16, 10]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132036_aux

theorem PEqualNP.Outside.L_meta_132036 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152696311133119024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132036_aux.witness (by decide +kernel)
