import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132522_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132522_aux

theorem PEqualNP.Outside.L_meta_132522 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3692801581026115328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132522_aux.witness (by decide +kernel)
