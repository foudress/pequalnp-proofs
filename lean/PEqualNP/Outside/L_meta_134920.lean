import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134920_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134920_aux

theorem PEqualNP.Outside.L_meta_134920 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12067245082239529072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134920_aux.witness (by decide +kernel)
