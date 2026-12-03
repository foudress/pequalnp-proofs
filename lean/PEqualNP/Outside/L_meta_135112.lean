import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135112_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135112_aux

theorem PEqualNP.Outside.L_meta_135112 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17169391858947697327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135112_aux.witness (by decide +kernel)
