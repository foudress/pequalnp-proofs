import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132422_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132422_aux

theorem PEqualNP.Outside.L_meta_132422 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441678550334500526 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132422_aux.witness (by decide +kernel)
