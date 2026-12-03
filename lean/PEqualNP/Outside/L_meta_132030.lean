import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132030_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [8, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132030_aux

theorem PEqualNP.Outside.L_meta_132030 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3874544308736771268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132030_aux.witness (by decide +kernel)
