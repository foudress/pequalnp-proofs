import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132004_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132004_aux

theorem PEqualNP.Outside.L_meta_132004 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13528727242691047920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132004_aux.witness (by decide +kernel)
