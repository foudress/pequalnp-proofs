import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135342_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135342_aux

theorem PEqualNP.Outside.L_meta_135342 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7369277444487948810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135342_aux.witness (by decide +kernel)
