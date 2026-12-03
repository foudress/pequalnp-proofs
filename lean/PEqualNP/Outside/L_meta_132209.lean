import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132209_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [8, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132209_aux

theorem PEqualNP.Outside.L_meta_132209 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294089725803787002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132209_aux.witness (by decide +kernel)
