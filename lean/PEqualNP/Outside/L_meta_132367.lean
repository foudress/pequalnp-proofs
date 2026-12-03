import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132367_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132367_aux

theorem PEqualNP.Outside.L_meta_132367 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432449348534382341 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132367_aux.witness (by decide +kernel)
