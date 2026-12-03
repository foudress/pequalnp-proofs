import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135589_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135589_aux

theorem PEqualNP.Outside.L_meta_135589 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9862188945433234524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135589_aux.witness (by decide +kernel)
