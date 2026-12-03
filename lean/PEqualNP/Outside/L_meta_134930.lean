import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134930_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_134930_aux

theorem PEqualNP.Outside.L_meta_134930 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151762553769817072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134930_aux.witness (by decide +kernel)
