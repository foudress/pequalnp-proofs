import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135064_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135064_aux

theorem PEqualNP.Outside.L_meta_135064 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72044347502820090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135064_aux.witness (by decide +kernel)
