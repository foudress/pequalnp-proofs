import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135232_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135232_aux

theorem PEqualNP.Outside.L_meta_135232 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442443816562595920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135232_aux.witness (by decide +kernel)
