import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132003_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132003_aux

theorem PEqualNP.Outside.L_meta_132003 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16638234375054344706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132003_aux.witness (by decide +kernel)
