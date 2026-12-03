import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134885_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134885_aux

theorem PEqualNP.Outside.L_meta_134885 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18134587958537945139 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134885_aux.witness (by decide +kernel)
