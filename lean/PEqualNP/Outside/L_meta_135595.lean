import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135595_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [13, 2]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135595_aux

theorem PEqualNP.Outside.L_meta_135595 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355301070339156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135595_aux.witness (by decide +kernel)
