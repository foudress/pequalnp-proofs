import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132502_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [13, 3]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [10, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132502_aux

theorem PEqualNP.Outside.L_meta_132502 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084821099004318976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132502_aux.witness (by decide +kernel)
