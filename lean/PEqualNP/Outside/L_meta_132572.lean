import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132572_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 11]⟩], 16⟩

end PEqualNP.Outside.L_meta_132572_aux

theorem PEqualNP.Outside.L_meta_132572 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14467603005006921935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132572_aux.witness (by decide +kernel)
