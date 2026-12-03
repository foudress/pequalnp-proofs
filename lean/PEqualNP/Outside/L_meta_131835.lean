import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131835_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [15, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_131835_aux

theorem PEqualNP.Outside.L_meta_131835 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321754038222949123 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131835_aux.witness (by decide +kernel)
