import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134935_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [12, 3]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_134935_aux

theorem PEqualNP.Outside.L_meta_134935 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149969798814754735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134935_aux.witness (by decide +kernel)
