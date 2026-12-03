import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132352_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [15, 0]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132352_aux

theorem PEqualNP.Outside.L_meta_132352 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12681860936986535796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132352_aux.witness (by decide +kernel)
