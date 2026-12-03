import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134895_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_134895_aux

theorem PEqualNP.Outside.L_meta_134895 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12628004362069737408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134895_aux.witness (by decide +kernel)
