import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135120_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135120_aux

theorem PEqualNP.Outside.L_meta_135120 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370742476970782735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135120_aux.witness (by decide +kernel)
