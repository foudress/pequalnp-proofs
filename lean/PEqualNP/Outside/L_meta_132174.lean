import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132174_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 1]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132174_aux

theorem PEqualNP.Outside.L_meta_132174 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9295429264826745984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132174_aux.witness (by decide +kernel)
