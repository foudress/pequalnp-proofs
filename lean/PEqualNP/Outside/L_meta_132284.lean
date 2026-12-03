import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132284_aux

theorem PEqualNP.Outside.L_meta_132284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361764884972452410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132284_aux.witness (by decide +kernel)
