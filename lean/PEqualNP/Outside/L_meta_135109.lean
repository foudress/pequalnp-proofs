import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135109_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135109_aux

theorem PEqualNP.Outside.L_meta_135109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14469441698608840591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135109_aux.witness (by decide +kernel)
