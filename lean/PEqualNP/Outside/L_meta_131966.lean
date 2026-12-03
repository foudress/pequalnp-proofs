import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131966_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [17, 11]⟩], 18⟩

end PEqualNP.Outside.L_meta_131966_aux

theorem PEqualNP.Outside.L_meta_131966 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15626911199923260416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131966_aux.witness (by decide +kernel)
