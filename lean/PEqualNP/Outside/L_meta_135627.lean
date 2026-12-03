import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135627_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135627_aux

theorem PEqualNP.Outside.L_meta_135627 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4015824502146048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135627_aux.witness (by decide +kernel)
