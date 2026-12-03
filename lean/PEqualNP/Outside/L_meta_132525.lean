import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132525_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132525_aux

theorem PEqualNP.Outside.L_meta_132525 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17506092379858971340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132525_aux.witness (by decide +kernel)
