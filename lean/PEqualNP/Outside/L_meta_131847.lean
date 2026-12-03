import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131847_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [15, 9]⟩], 16⟩

end PEqualNP.Outside.L_meta_131847_aux

theorem PEqualNP.Outside.L_meta_131847 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15947809178060368554 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131847_aux.witness (by decide +kernel)
