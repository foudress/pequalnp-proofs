import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132063_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132063_aux

theorem PEqualNP.Outside.L_meta_132063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16318549673239349452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132063_aux.witness (by decide +kernel)
