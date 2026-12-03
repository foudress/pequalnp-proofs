import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132460_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132460_aux

theorem PEqualNP.Outside.L_meta_132460 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17164250328398626837 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132460_aux.witness (by decide +kernel)
