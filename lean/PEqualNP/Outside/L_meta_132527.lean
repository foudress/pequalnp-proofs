import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132527_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [14, 1]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132527_aux

theorem PEqualNP.Outside.L_meta_132527 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5620576912763014304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132527_aux.witness (by decide +kernel)
