import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132415_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [14, 2]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_132415_aux

theorem PEqualNP.Outside.L_meta_132415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18212781193592625232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132415_aux.witness (by decide +kernel)
