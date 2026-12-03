import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132032_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_132032_aux

theorem PEqualNP.Outside.L_meta_132032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350759641977900493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132032_aux.witness (by decide +kernel)
