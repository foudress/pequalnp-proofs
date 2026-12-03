import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135507_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135507_aux

theorem PEqualNP.Outside.L_meta_135507 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611474909878182122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135507_aux.witness (by decide +kernel)
