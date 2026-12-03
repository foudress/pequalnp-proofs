import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134917_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134917_aux

theorem PEqualNP.Outside.L_meta_134917 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401651233516342366 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134917_aux.witness (by decide +kernel)
