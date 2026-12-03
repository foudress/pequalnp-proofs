import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132528_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132528_aux

theorem PEqualNP.Outside.L_meta_132528 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608477256319135980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132528_aux.witness (by decide +kernel)
