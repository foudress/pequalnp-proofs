import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134914_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134914_aux

theorem PEqualNP.Outside.L_meta_134914 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14631175713499818 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134914_aux.witness (by decide +kernel)
