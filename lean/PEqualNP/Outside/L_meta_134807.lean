import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134807_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134807_aux

theorem PEqualNP.Outside.L_meta_134807 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6188124389571600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134807_aux.witness (by decide +kernel)
