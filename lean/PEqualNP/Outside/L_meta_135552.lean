import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135552_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_135552_aux

theorem PEqualNP.Outside.L_meta_135552 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196728492062685872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135552_aux.witness (by decide +kernel)
