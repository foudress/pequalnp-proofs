import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135319_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135319_aux

theorem PEqualNP.Outside.L_meta_135319 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084522862180958036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135319_aux.witness (by decide +kernel)
