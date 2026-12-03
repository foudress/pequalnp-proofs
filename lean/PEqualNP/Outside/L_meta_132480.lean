import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132480_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_132480_aux

theorem PEqualNP.Outside.L_meta_132480 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (140159081083043566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132480_aux.witness (by decide +kernel)
