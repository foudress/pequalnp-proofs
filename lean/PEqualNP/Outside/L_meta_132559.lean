import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132559_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 12]⟩], 16⟩

end PEqualNP.Outside.L_meta_132559_aux

theorem PEqualNP.Outside.L_meta_132559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221482333181378288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132559_aux.witness (by decide +kernel)
