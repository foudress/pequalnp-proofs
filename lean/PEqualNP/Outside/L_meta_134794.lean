import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134794_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134794_aux

theorem PEqualNP.Outside.L_meta_134794 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10343090534279705202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134794_aux.witness (by decide +kernel)
