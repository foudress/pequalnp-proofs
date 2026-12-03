import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132014_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [15, 2]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132014_aux

theorem PEqualNP.Outside.L_meta_132014 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18300621009846337328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132014_aux.witness (by decide +kernel)
