import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135164_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_135164_aux

theorem PEqualNP.Outside.L_meta_135164 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689556403198272836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135164_aux.witness (by decide +kernel)
