import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131882_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131882_aux

theorem PEqualNP.Outside.L_meta_131882 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9847966112567503616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131882_aux.witness (by decide +kernel)
