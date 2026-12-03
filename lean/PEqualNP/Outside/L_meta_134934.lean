import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134934_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134934_aux

theorem PEqualNP.Outside.L_meta_134934 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12264146432192941630 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134934_aux.witness (by decide +kernel)
