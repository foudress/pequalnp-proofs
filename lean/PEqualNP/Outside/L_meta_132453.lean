import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132453_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [16, 13]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132453_aux

theorem PEqualNP.Outside.L_meta_132453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835181203814576247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132453_aux.witness (by decide +kernel)
