import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134928_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134928_aux

theorem PEqualNP.Outside.L_meta_134928 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14978426294186082128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134928_aux.witness (by decide +kernel)
