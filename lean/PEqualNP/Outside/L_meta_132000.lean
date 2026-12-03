import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132000_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132000_aux

theorem PEqualNP.Outside.L_meta_132000 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433739999364107485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132000_aux.witness (by decide +kernel)
