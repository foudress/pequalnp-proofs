import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132541_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [15, 12]⟩], 16⟩

end PEqualNP.Outside.L_meta_132541_aux

theorem PEqualNP.Outside.L_meta_132541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18393521401614222018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132541_aux.witness (by decide +kernel)
