import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132159_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.or, [16, 13]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132159_aux

theorem PEqualNP.Outside.L_meta_132159 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472535815169262796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132159_aux.witness (by decide +kernel)
