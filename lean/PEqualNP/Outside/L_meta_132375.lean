import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132375_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_132375_aux

theorem PEqualNP.Outside.L_meta_132375 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437737703114212339 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132375_aux.witness (by decide +kernel)
