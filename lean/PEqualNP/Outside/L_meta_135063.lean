import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135063_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135063_aux

theorem PEqualNP.Outside.L_meta_135063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3743879853562414148 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135063_aux.witness (by decide +kernel)
