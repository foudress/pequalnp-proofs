import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135320_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135320_aux

theorem PEqualNP.Outside.L_meta_135320 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17728146186700289911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135320_aux.witness (by decide +kernel)
