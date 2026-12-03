import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132050_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132050_aux

theorem PEqualNP.Outside.L_meta_132050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14736023796775432625 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132050_aux.witness (by decide +kernel)
