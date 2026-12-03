import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135067_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [1, 15]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135067_aux

theorem PEqualNP.Outside.L_meta_135067 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12010597723690241036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135067_aux.witness (by decide +kernel)
