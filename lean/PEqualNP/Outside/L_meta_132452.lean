import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132452_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132452_aux

theorem PEqualNP.Outside.L_meta_132452 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465633199864086591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132452_aux.witness (by decide +kernel)
