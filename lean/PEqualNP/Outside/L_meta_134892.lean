import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134892_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_134892_aux

theorem PEqualNP.Outside.L_meta_134892 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13524046953533406988 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134892_aux.witness (by decide +kernel)
