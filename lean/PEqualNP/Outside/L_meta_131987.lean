import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131987_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.or, [0, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131987_aux

theorem PEqualNP.Outside.L_meta_131987 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867447383218598434 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131987_aux.witness (by decide +kernel)
