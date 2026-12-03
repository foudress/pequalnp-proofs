import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132144_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132144_aux

theorem PEqualNP.Outside.L_meta_132144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18406471595270138980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132144_aux.witness (by decide +kernel)
