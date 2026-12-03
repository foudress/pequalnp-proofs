import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135584_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135584_aux

theorem PEqualNP.Outside.L_meta_135584 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70650194827035848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135584_aux.witness (by decide +kernel)
