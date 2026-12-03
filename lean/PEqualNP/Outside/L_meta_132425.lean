import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132425_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132425_aux

theorem PEqualNP.Outside.L_meta_132425 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432107701389427535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132425_aux.witness (by decide +kernel)
