import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132538_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 12]⟩], 16⟩

end PEqualNP.Outside.L_meta_132538_aux

theorem PEqualNP.Outside.L_meta_132538 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746751529457968878 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132538_aux.witness (by decide +kernel)
