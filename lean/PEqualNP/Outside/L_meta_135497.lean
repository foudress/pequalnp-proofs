import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135497_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135497_aux

theorem PEqualNP.Outside.L_meta_135497 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213020506689948919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135497_aux.witness (by decide +kernel)
