import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132394_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132394_aux

theorem PEqualNP.Outside.L_meta_132394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18254756217207442447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132394_aux.witness (by decide +kernel)
