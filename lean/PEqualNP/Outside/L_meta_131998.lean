import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131998_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131998_aux

theorem PEqualNP.Outside.L_meta_131998 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441688565631748891 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131998_aux.witness (by decide +kernel)
