import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132066_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_132066_aux

theorem PEqualNP.Outside.L_meta_132066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226291993552672848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132066_aux.witness (by decide +kernel)
