import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131816_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131816_aux

theorem PEqualNP.Outside.L_meta_131816 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9114738127375625864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131816_aux.witness (by decide +kernel)
