import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135302_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [16, 8]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135302_aux

theorem PEqualNP.Outside.L_meta_135302 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18211989673870225408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135302_aux.witness (by decide +kernel)
