import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132476_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132476_aux

theorem PEqualNP.Outside.L_meta_132476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441694081176108270 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132476_aux.witness (by decide +kernel)
