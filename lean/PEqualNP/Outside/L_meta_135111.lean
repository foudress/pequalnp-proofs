import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135111_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135111_aux

theorem PEqualNP.Outside.L_meta_135111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17332244488890373631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135111_aux.witness (by decide +kernel)
