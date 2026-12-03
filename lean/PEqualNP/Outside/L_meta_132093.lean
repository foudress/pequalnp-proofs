import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132093_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [16, 10]⟩], 17⟩

end PEqualNP.Outside.L_meta_132093_aux

theorem PEqualNP.Outside.L_meta_132093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16197416821173517307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132093_aux.witness (by decide +kernel)
