import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132179_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.and, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_132179_aux

theorem PEqualNP.Outside.L_meta_132179 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1238584180920571084 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132179_aux.witness (by decide +kernel)
