import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135157_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135157_aux

theorem PEqualNP.Outside.L_meta_135157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18301782259961172479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135157_aux.witness (by decide +kernel)
