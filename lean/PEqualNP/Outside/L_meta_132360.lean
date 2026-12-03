import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132360_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132360_aux

theorem PEqualNP.Outside.L_meta_132360 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17511108056838559197 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132360_aux.witness (by decide +kernel)
