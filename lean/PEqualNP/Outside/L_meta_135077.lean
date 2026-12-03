import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_135077_aux

theorem PEqualNP.Outside.L_meta_135077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014586156669928363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135077_aux.witness (by decide +kernel)
