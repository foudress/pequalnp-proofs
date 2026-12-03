import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132221_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132221_aux

theorem PEqualNP.Outside.L_meta_132221 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445746801446005248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132221_aux.witness (by decide +kernel)
