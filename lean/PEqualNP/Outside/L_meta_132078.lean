import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132078_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [5, 15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132078_aux

theorem PEqualNP.Outside.L_meta_132078 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374122417324946933 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132078_aux.witness (by decide +kernel)
