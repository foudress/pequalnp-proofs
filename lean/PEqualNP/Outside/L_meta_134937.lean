import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134937_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134937_aux

theorem PEqualNP.Outside.L_meta_134937 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217019416653620804 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134937_aux.witness (by decide +kernel)
