import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134898_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_134898_aux

theorem PEqualNP.Outside.L_meta_134898 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216739040786566348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134898_aux.witness (by decide +kernel)
