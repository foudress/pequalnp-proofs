import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132370_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [16, 8]⟩], 17⟩

end PEqualNP.Outside.L_meta_132370_aux

theorem PEqualNP.Outside.L_meta_132370 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14978145527065742588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132370_aux.witness (by decide +kernel)
