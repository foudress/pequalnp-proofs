import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134798_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134798_aux

theorem PEqualNP.Outside.L_meta_134798 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422762110205631965 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134798_aux.witness (by decide +kernel)
