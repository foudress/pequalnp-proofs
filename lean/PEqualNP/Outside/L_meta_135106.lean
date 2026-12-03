import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135106_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135106_aux

theorem PEqualNP.Outside.L_meta_135106 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18081982336735392546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135106_aux.witness (by decide +kernel)
