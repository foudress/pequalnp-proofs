import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134896_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134896_aux

theorem PEqualNP.Outside.L_meta_134896 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (129761922828075914 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134896_aux.witness (by decide +kernel)
