import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132393_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [14, 1]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [17, 11]⟩], 18⟩

end PEqualNP.Outside.L_meta_132393_aux

theorem PEqualNP.Outside.L_meta_132393 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151337632326009032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132393_aux.witness (by decide +kernel)
