import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135276_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135276_aux

theorem PEqualNP.Outside.L_meta_135276 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908714040159092157 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135276_aux.witness (by decide +kernel)
