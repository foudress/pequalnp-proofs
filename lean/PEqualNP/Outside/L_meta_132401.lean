import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132401_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132401_aux

theorem PEqualNP.Outside.L_meta_132401 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12587205320964488446 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132401_aux.witness (by decide +kernel)
