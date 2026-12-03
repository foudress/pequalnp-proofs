import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132384_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [15, 7]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132384_aux

theorem PEqualNP.Outside.L_meta_132384 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3471990319890493440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132384_aux.witness (by decide +kernel)
