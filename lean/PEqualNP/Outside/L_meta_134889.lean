import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134889_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134889_aux

theorem PEqualNP.Outside.L_meta_134889 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1139129007460250368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134889_aux.witness (by decide +kernel)
