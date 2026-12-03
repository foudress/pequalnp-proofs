import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134902_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134902_aux

theorem PEqualNP.Outside.L_meta_134902 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9851773720748219733 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134902_aux.witness (by decide +kernel)
