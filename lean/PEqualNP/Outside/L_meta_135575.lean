import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135575_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_135575_aux

theorem PEqualNP.Outside.L_meta_135575 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373654025079637967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135575_aux.witness (by decide +kernel)
