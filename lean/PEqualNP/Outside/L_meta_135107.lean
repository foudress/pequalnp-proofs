import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135107_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [6, 16]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135107_aux

theorem PEqualNP.Outside.L_meta_135107 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17366425521193352204 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135107_aux.witness (by decide +kernel)
