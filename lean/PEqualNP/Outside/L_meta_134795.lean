import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134795_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [15, 8]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134795_aux

theorem PEqualNP.Outside.L_meta_134795 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6172746285645826570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134795_aux.witness (by decide +kernel)
