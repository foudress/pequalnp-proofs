import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132226_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132226_aux

theorem PEqualNP.Outside.L_meta_132226 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5524228582259957920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132226_aux.witness (by decide +kernel)
