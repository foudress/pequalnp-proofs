import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132110_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132110_aux

theorem PEqualNP.Outside.L_meta_132110 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441955186032442760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132110_aux.witness (by decide +kernel)
