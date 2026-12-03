import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132359_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [17, 10]⟩], 18⟩

end PEqualNP.Outside.L_meta_132359_aux

theorem PEqualNP.Outside.L_meta_132359 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12392515703484841984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132359_aux.witness (by decide +kernel)
