import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135637_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.and, [14, 0]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135637_aux

theorem PEqualNP.Outside.L_meta_135637 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12315834138077725125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135637_aux.witness (by decide +kernel)
