import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132403_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [17, 11]⟩], 18⟩

end PEqualNP.Outside.L_meta_132403_aux

theorem PEqualNP.Outside.L_meta_132403 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48606849264017160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132403_aux.witness (by decide +kernel)
