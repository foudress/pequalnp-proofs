import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131870_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [16, 9]⟩], 17⟩

end PEqualNP.Outside.L_meta_131870_aux

theorem PEqualNP.Outside.L_meta_131870 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13801491652126751996 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131870_aux.witness (by decide +kernel)
