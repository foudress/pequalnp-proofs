import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135260_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135260_aux

theorem PEqualNP.Outside.L_meta_135260 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422800004699868287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135260_aux.witness (by decide +kernel)
