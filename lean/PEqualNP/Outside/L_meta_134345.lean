import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134345_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_134345_aux

theorem PEqualNP.Outside.L_meta_134345 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10055891272772474325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134345_aux.witness (by decide +kernel)
