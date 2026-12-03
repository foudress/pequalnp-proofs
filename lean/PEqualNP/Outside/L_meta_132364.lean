import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132364_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132364_aux

theorem PEqualNP.Outside.L_meta_132364 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14915058626019162111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132364_aux.witness (by decide +kernel)
