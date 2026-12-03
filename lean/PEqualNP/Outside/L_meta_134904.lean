import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134904_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134904_aux

theorem PEqualNP.Outside.L_meta_134904 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17305064489806701175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134904_aux.witness (by decide +kernel)
