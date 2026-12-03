import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134799_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_134799_aux

theorem PEqualNP.Outside.L_meta_134799 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014671415998951477 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134799_aux.witness (by decide +kernel)
