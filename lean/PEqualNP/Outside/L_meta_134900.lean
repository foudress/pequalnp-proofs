import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134900_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134900_aux

theorem PEqualNP.Outside.L_meta_134900 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659337004799817159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134900_aux.witness (by decide +kernel)
