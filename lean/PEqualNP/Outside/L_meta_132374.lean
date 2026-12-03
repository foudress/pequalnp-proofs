import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132374_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [1, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132374_aux

theorem PEqualNP.Outside.L_meta_132374 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459739456700992524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132374_aux.witness (by decide +kernel)
