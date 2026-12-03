import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134936_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 10]⟩], 17⟩

end PEqualNP.Outside.L_meta_134936_aux

theorem PEqualNP.Outside.L_meta_134936 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14621741014699397120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134936_aux.witness (by decide +kernel)
