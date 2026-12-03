import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135270_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135270_aux

theorem PEqualNP.Outside.L_meta_135270 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18100805808215358156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135270_aux.witness (by decide +kernel)
