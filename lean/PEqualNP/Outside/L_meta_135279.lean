import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135279_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135279_aux

theorem PEqualNP.Outside.L_meta_135279 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3057427790116438080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135279_aux.witness (by decide +kernel)
