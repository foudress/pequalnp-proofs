import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132082_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132082_aux

theorem PEqualNP.Outside.L_meta_132082 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230563530017315217 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132082_aux.witness (by decide +kernel)
