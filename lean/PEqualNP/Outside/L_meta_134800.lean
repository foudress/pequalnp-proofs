import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134800_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_134800_aux

theorem PEqualNP.Outside.L_meta_134800 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17343273860300901773 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134800_aux.witness (by decide +kernel)
